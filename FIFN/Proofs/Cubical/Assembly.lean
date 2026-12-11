module

public import FIFN.Proofs.Cubical.HalfIntegral
public import FIFN.Proofs.Cubical.SubdivisionBoundary

/-! # The rounded lift and its multiscale corrections (§3.3) -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace FIFN

/-- The lift in Proposition 3.1, its terminal boundary, half-integral defect and mass bound. -/
theorem multiscale_construction {d k : ℕ} {H : ℝ}
    (prism : ∀ (j : ℕ) (δ : Shift d) (B : Chain d k ℝ), twiceIntegral B →
      (∀ l : ℕ, ∀ e : k = l+1, boundary (e ▸ B : Chain d (l+1) ℝ) = 0) →
      ∃ P : Chain d (k+1) ℝ, boundary P = subdivide (2^(j+1)) (coarsen δ B)-subdivide (2^j) B ∧
        twiceIntegral P ∧ mass 1 P ≤ H*2^j*mass (2^j) B)
    (R : Chain d (k+1) ℝ) (hb : boundary (modOne R) = 0) {s : ℝ} (hs : s ∈ Threshold)
    (N : ℕ) (σ : Fin N → Shift d) :
    ∃ Z : Chain d (k+1) ℝ, twiceIntegral (R-Z) ∧
      boundary Z = subdivide (2^N) (boundary (roundReal s (iterCoarsen R N σ))) ∧
      mass 1 Z ≤ 3 * mass 1 (modOne R) + historyCost H R N σ s := by
  have h₀ : 0 ≤ s := by linarith [hs.1]
  induction N with
  | zero =>
    refine ⟨roundReal s R, twiceIntegral_round_diff h₀ R, by simp [iterCoarsen], ?_⟩
    simpa only [roundReal, historyCost, add_zero] using rounded_mass_bound hs (by norm_num : (0 : ℝ) ≤ 1) (modOne R)
  | succ j ih =>
    let τ := fun i : Fin j => σ i.castSucc
    let δ := σ (Fin.last j)
    let Y := iterCoarsen R j τ
    let A := roundReal s Y
    let A' := roundReal s (coarsen δ Y)
    have hbY : boundary (modOne Y) = 0 := by rw [← iterCoarsen_modOne]; exact iterCoarsen_cycle hb j τ
    obtain ⟨Z,hZ,hZb,hZm⟩ := ih τ
    change boundary Z = subdivide (2^j) (boundary A) at hZb
    have hB : ∀ l, ∀ e : k = l+1, boundary (e ▸ boundary A : Chain d (l+1) ℝ) = 0 := by
      intro l e; subst k; exact boundary_boundary _
    obtain ⟨P,hPb,hP,hPm⟩ := prism j δ (boundary A) (twiceIntegral_round_boundary h₀ hbY) hB
    let D := subdivide (2^(j+1)) (coarsen δ A-A')
    have hD : twiceIntegral D := twiceIntegral_subdivide (twiceIntegral_commutator h₀ δ Y) _
    refine ⟨Z+P-D, ?_, ?_, ?_⟩
    · rw [show R-(Z+P-D) = (R-Z)-P+D by abel]
      exact twiceIntegral_add (twiceIntegral_sub hZ hP) hD
    · change boundary (Z+P-D) = subdivide (2^(j+1)) (boundary A')
      simp only [D, boundary_sub, boundary_add, boundary_subdivide, boundary_coarsen,
        subdivide_sub, hZb, hPb]
      abel
    · have hmD : mass 1 D ≤ mass (2^(j+1)) (coarsen δ A-A') := by
        simpa only [D,Nat.cast_pow,Nat.cast_ofNat] using mass_subdivide_le (2^(j+1)) (coarsen δ A-A')
      change mass 1 (Z+P-D) ≤ 3 * mass 1 (modOne R) + (historyCost H R j τ s +
        (mass (2^(j+1)) (coarsen δ A-A') + H*2^j*mass (2^j) (boundary A)))
      linarith [mass_add_le (by norm_num : (0:ℝ) ≤ 1) Z P,mass_sub_le 1 (by norm_num) (Z+P) D]

/-- Choose a history on which the circle-valued chain vanishes and the sum of the stage costs controls the lift. -/
theorem lifting_up_to_two_of_branching_prism (h36 : Challenge.proposition3_6)
    (hpr : Intermediate.coarseningPrism) : Challenge.proposition3_1 := by
  intro d k _
  by_cases hd : k+1 ≤ d
  · obtain ⟨H, hH, prism⟩ := hpr d k hd
    let C := 8 + 32 * H * (k+1 : ℝ)
    have hC : 0 < C := by dsimp [C]; positivity
    refine ⟨3 + 8*C, by positivity, ?_⟩
    intro R hb
    by_cases hR : R = 0
    · subst R
      exact ⟨0, by simp [halfResidue], by simp [boundary], by simp [mass_eq]⟩
    let X := representativeChain R
    have hX : modOne X = R := modOne_representative R
    have hmX : mass 1 X = mass 1 R := mass_representative 1 R
    have hbX : boundary (modOne X) = 0 := hX ▸ hb
    obtain ⟨N, hn⟩ := many_terminal_histories hd R
    have havg := history_bound h36 hd hH.le X hbX N
    rw [hmX] at havg
    obtain ⟨σ, s, hs, hz, hcost⟩ := choose_terminal _ _ (mul_pos hC (mass_one_pos hR)) hn
      (history_integrable H X N) (fun τ t _ => history_nonneg hH.le X N τ t) havg
    have terminal : iterCoarsen R N σ = 0 :=
      Finsupp.support_eq_empty.mp (Finset.card_eq_zero.mp hz)
    have rounded_zero : roundReal s (iterCoarsen X N σ) = 0 := by
      rw [roundReal, ← iterCoarsen_modOne, hX, terminal]
      ext Q
      simp [rounded]
    obtain ⟨Z, hdefect, hbdry, hmass⟩ := multiscale_construction prism X hbX hs N σ
    refine ⟨Z, ?_, by simpa [rounded_zero, boundary] using hbdry, ?_⟩
    · simpa only [map_sub, hX] using (twiceIntegral_iff _).mp hdefect
    · rw [hX] at hmass
      change historyCost H X N σ s ≤ 8 * (C * mass 1 R) at hcost
      linarith
  · refine ⟨1, by norm_num, ?_⟩
    intro R _
    rw [chain_eq_zero_of_dim (by omega) R]
    exact ⟨0, by simp [halfResidue], by simp [boundary], by simp [mass_eq]⟩

/-- Subtracting the closed lift gives a half-integral filling of the same boundary. -/
theorem half_filling_of_branching_prism (h36 : Challenge.proposition3_6)
    (hpr : Intermediate.coarseningPrism) : Intermediate.halfIntegralFilling := by
  intro d k hd
  obtain ⟨C, hC, lift⟩ := lifting_up_to_two_of_branching_prism h36 hpr d k hd
  refine ⟨1+C, by positivity, ?_⟩
  intro R hb
  obtain ⟨Z, hZ, hz, hm⟩ := lift (modOne R) (modOne_cycle hb)
  refine ⟨R-Z, by rw [boundary_sub, hz, sub_zero], by rwa [map_sub], ?_⟩
  have hmass := hm.trans (mul_le_mul_of_nonneg_left (mass_modOne_le 1 (by norm_num) R) hC.le)
  linarith [mass_sub_le 1 (by norm_num) R Z]

theorem cubical_filling_of_branching_prism_young (h36 : Challenge.proposition3_6)
    (hp : Intermediate.coarseningPrism) (hy : Intermediate.youngModTwo) : Challenge.theorem1_4 :=
  filling_of_lifting (lifting_of_half_lifting (lifting_up_to_two_of_branching_prism h36 hp) hy)

end FIFN
