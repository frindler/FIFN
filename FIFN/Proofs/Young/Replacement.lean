module

public import FIFN.Proofs.Young.Prism
public import FIFN.Proofs.Cubical.Multiscale
public import FIFN.Proofs.Cubical.NestedSubdivision
public import FIFN.Proofs.Cubical.BoundarySquared

/-! # Cheap replacements by dyadic coarsening

For every history of shifts we construct a prism correction. Its mean cost
is bounded by a geometric sum over the scales. This one estimate controls
both the price of choosing a single history and the mean surviving volume.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

variable {d k : ℕ}

/-- In unit-grid coordinates the j-th step costs at most
`2^d * 2^j` times the original boundary size on average. -/
def budget (n : ℕ) (price : ℝ) (T : Chain d (k+1) (ZMod 2)) : ℝ :=
  (2:ℝ)^d * (2^n - 1) * (boundary T).support.card + price * T.support.card

/-- Split a history at its first shift. The library recursion removes
the final shift, which is convenient when extending a history. -/
theorem iterCoarsen_first {p : ℕ} {G : Type*} [AddCommGroup G]
    (T : Chain d p G) (n : ℕ) (σ : Fin (n+1) → Shift d) :
    iterCoarsen T (n+1) σ =
      iterCoarsen (coarsen (σ 0) T) n (fun i => σ i.succ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterCoarsen, ih, iterCoarsen]
    rfl

theorem iterCoarsen_cons {p : ℕ} {G : Type*} [AddCommGroup G]
    (T : Chain d p G) (δ : Shift d) (n : ℕ) (σ : Fin n → Shift d) :
    iterCoarsen T (n+1) (Fin.cons δ σ) = iterCoarsen (coarsen δ T) n σ := by
  simp [iterCoarsen_first]

theorem boundary_iter {G : Type*} [AddCommGroup G] (T : Chain d (k+1) G)
    (n : ℕ) (σ : Fin n → Shift d) :
    boundary (iterCoarsen T n σ) = iterCoarsen (boundary T) n σ := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterCoarsen, boundary_coarsen, ih, iterCoarsen]

/-- All histories admit corrections. An appended shift costs one prism
on the coarsened boundary, subdivided back to the original unit grid. -/
theorem mean_prism (hd : k+1 ≤ d) (T : Chain d (k+1) (ZMod 2)) (n : ℕ) :
    ∃ P : (Fin n → Shift d) → Chain d (k+1) (ZMod 2),
      (∀ σ, boundary (P σ + subdivide (2^n) (iterCoarsen T n σ)) = boundary T) ∧
      average (fun σ => ((P σ).support.card : ℝ)) ≤
        (2:ℝ)^d * (2^n - 1) * (boundary T).support.card := by
  induction n with
  | zero => exact ⟨fun _ => 0, by simp [iterCoarsen], by simp [average_const]⟩
  | succ n ih =>
    obtain ⟨P,hb,hp⟩ := ih
    let B := fun τ => boundary (iterCoarsen T n τ)
    have hc (τ) : isCycle (B τ) := by
      intro l e
      subst k
      exact boundary_boundary _
    choose V hv hm using fun τ δ => prism_two δ (B τ) (hc τ)
    let W := fun τ δ => P τ + subdivide (2^n) (V τ δ)
    refine ⟨fun σ => W (fun i => σ i.castSucc) (σ (Fin.last n)), ?_, ?_⟩
    · intro σ
      let τ := fun i : Fin n => σ i.castSucc
      let δ := σ (Fin.last n)
      rw [iterCoarsen, pow_succ', ← subdivide_comp]
      change boundary (W τ δ + subdivide (2^n) (subdivide 2 (coarsen δ (iterCoarsen T n τ)))) = _
      unfold W
      rw [add_assoc, ← subdivide_add, boundary_add, boundary_subdivide,
        boundary_add, hv, boundary_subdivide, boundary_coarsen]
      unfold B
      rw [sub_add_cancel]
      simpa only [boundary_add, boundary_subdivide] using hb τ
    · have hs (τ) (δ) : ((W τ δ).support.card : ℝ) ≤
          ((P τ).support.card : ℝ) + ((2:ℝ)^n)^(k+1) * (2^d *
            ((iterCoarsen (boundary T) n τ).support.card : ℝ)) := by
        have h := hm τ δ
        unfold B at h
        rw [boundary_iter] at h
        apply (card_add_le _ _).trans
        apply add_le_add le_rfl
        rw [card_subdivide_dyadic]
        exact mul_le_mul_of_nonneg_left h (by positivity)
      rw [average_snoc (fun τ δ => ((W τ δ).support.card : ℝ))]
      apply (average_mono (fun τ => average_mono (hs τ))).trans
      simp only [average_const, average_add, average_mul]
      apply (add_le_add hp (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (avg_support_iter (Nat.le_of_succ_le hd) (boundary T) n)
          (by positivity)) (by positivity))).trans_eq
      rw [pow_succ ((2:ℝ)^n) k, ← pow_mul, ← pow_mul, mul_comm k n, pow_succ (2:ℝ) n]
      field_simp
      ring

/-- Every same-boundary lower bound must be paid for by the mean prism
cost and the mean volume of the surviving coarse cells together. -/
theorem mean_competitor (hd : k+1 ≤ d) (T : Chain d (k+1) (ZMod 2)) (n : ℕ)
    {L : ℝ} (hl : ∀ F : Chain d (k+1) (ZMod 2), boundary F = boundary T → L ≤ (F.support.card : ℝ)) :
    L ≤ (2:ℝ)^d * (2^n - 1) * (boundary T).support.card +
      average (fun σ : Fin n → Shift d => ((2:ℝ)^n)^(k+1) *
        ((iterCoarsen T n σ).support.card : ℝ)) := by
  obtain ⟨P,hb,hp⟩ := mean_prism hd T n
  rw [← average_const (α := Fin n → Shift d) L]
  apply le_trans _ (add_le_add hp le_rfl)
  rw [← average_add]
  apply average_mono
  intro σ
  apply (hl _ (hb σ)).trans
  simpa only [card_subdivide_dyadic] using card_add_le (P σ) (subdivide (2^n) (iterCoarsen T n σ))

/-- Choose one history controlling both the boundary correction and the
surviving coarse volume. The sum of the correction and the subdivided
terminal chain has exactly the original boundary. -/
theorem weighted_replacement (hd : k+1 ≤ d) (T : Chain d (k+1) (ZMod 2))
    (n : ℕ) {price : ℝ} (hp : 0 ≤ price) :
    ∃ (σ : Fin n → Shift d) (P : Chain d (k+1) (ZMod 2)),
      boundary (P + subdivide (2^n) (iterCoarsen T n σ)) = boundary T ∧
      (P.support.card : ℝ) + price * ((2:ℝ)^n)^(k+1) *
        (iterCoarsen T n σ).support.card ≤ budget n price T := by
  obtain ⟨P,hb,hp'⟩ := mean_prism hd T n
  let cost := fun σ => ((P σ).support.card : ℝ) + price * ((2:ℝ)^n)^(k+1) *
    (iterCoarsen T n σ).support.card
  obtain ⟨σ,_,hmin⟩ := Finset.univ.exists_min_image cost Finset.univ_nonempty
  refine ⟨σ,P σ,hb σ,?_⟩
  have h := average_mono (fun τ => hmin τ (Finset.mem_univ _))
  rw [average_const] at h
  apply h.trans
  unfold cost budget
  rw [average_add, average_mul]
  apply add_le_add hp'
  apply (mul_le_mul_of_nonneg_left (avg_support_iter hd T n) (by positivity)).trans_eq
  rw [← pow_mul, ← pow_mul, mul_comm (k+1) n]
  field_simp

/-- With price zero the correction costs at most the usual prism estimate.
The other term counts the terminal cells at their full dyadic volume. -/
theorem coarse_replacement (hd : k+1 ≤ d) (T : Chain d (k+1) (ZMod 2)) (n : ℕ) :
    ∃ (σ : Fin n → Shift d) (F : Chain d (k+1) (ZMod 2)), boundary F = boundary T ∧
      (F.support.card : ℝ) ≤ (2:ℝ)^d * (2:ℝ)^n * (boundary T).support.card +
        ((2:ℝ)^n)^(k+1) * (iterCoarsen T n σ).support.card := by
  obtain ⟨σ,P,hb,hp⟩ := weighted_replacement hd T n (le_refl 0)
  refine ⟨σ, _, hb, (card_add_le _ _).trans (add_le_add ?_ ?_)⟩
  · simp only [budget, zero_mul, add_zero] at hp
    linarith [show 0 ≤ (2:ℝ)^d * (boundary T).support.card by positivity]
  · exact (card_subdivide_dyadic n _).le

/-- If the support occupies less than half the volume of one mesh cell,
there is a replacement costing at most twice the total prism estimate. -/
theorem small_replacement (hd : k+1 ≤ d) (T : Chain d (k+1) (ZMod 2)) (n : ℕ)
    (h : 2 * (T.support.card : ℝ) < ((2:ℝ)^n)^(k+1)) :
    ∃ F : Chain d (k+1) (ZMod 2), boundary F = boundary T ∧
      (F.support.card : ℝ) ≤ 2 * (2:ℝ)^d * (2:ℝ)^n * (boundary T).support.card := by
  by_cases hz : boundary T = 0
  · exact ⟨0, by rw [hz]; simp [boundary], by simp [hz]⟩
  have hb : 0 < ((boundary T).support.card : ℝ) := by
    exact_mod_cast (Finsupp.support_nonempty_iff.mpr hz).card_pos
  let L := 2 * (2:ℝ)^d * (2:ℝ)^n * (boundary T).support.card
  let price := L / ((2:ℝ)^n)^(k+1)
  have hp : 0 < price := by unfold price L; positivity
  have he : price * ((2:ℝ)^n)^(k+1) = L :=
    div_mul_cancel₀ _ (by positivity)
  have hlt : budget n price T < L := by
    have hcost := mul_lt_mul_of_pos_left h hp
    rw [he] at hcost
    unfold budget
    unfold L at *
    linarith [show 0 < (2:ℝ)^d * (boundary T).support.card by positivity]
  obtain ⟨σ,P,hP,hm⟩ := weighted_replacement hd T n hp.le
  rw [he] at hm
  have hz : iterCoarsen T n σ = 0 := by
    by_contra hn
    have hc : (1:ℝ) ≤ (iterCoarsen T n σ).support.card := by
      exact_mod_cast (Finsupp.support_nonempty_iff.mpr hn).card_pos
    have hl : 0 ≤ L := by unfold L; positivity
    linarith only [hlt,hm,mul_le_mul_of_nonneg_left hc hl,
      show (0:ℝ) ≤ P.support.card by positivity]
  simp only [hz, subdivide_zero, add_zero, Finsupp.support_zero, Finset.card_empty,
    Nat.cast_zero, mul_zero] at hP hm
  exact ⟨P,hP,hm.trans hlt.le⟩

end FIFN.Young
