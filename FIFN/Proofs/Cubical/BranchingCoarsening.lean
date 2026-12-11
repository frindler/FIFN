module

public import FIFN.Proofs.Cubical.Penalty
public import FIFN.Proofs.Cubical.TileLookup

/-! # Branching under dyadic coarsening (Proposition 3.6) -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace FIFN

theorem beta_faceSum {d k : ℕ} {G : Type*} [NormedAddCommGroup G] (R : Chain d (k+1) G) (F : Cube d k) :
    beta R F = faceSum (fun x => V ‖x‖) R F / 2 - V (faceSum (‖·‖) R F / 2) := by
  rw [faceSum_eq (fun x : G => V ‖x‖) (by simp) R F,faceSum_eq (fun x : G => ‖x‖) norm_zero R F]; rfl

private theorem aligned_parents_iff {d k : ℕ} (F : Cube d k) (a : Fin d) (ha : a ∉ activeAxes F) (b : Bool) :
    aligned (parentCell F a ha b) ↔ ∀ c, c ∉ insert a (activeAxes F) → F.base c%2=0 := by
  unfold aligned
  rw [parent_axes]
  constructor <;> intro h c hc
  all_goals
    have hn : a ≠ c := fun e => hc (e ▸ Finset.mem_insert_self _ _)
    simpa only [parentCell,slide,withBase,extrude,shiftVertex,ite_eq_right hn,add_zero] using h c hc

private theorem parent_middle {d k : ℕ} {G : Type*} [AddCommGroup G] (R : Chain d (k+1) G) (F : Cube d k)
    (a : Fin d) (ha : a ∉ activeAxes F) (hz : F.base a%2 ≠ 0) :
    subdivide 2 R (parentCell F a ha true) = subdivide 2 R (parentCell F a ha false) := by
  have he : ancestor (parentCell F a ha true) = ancestor (parentCell F a ha false) := by
    apply Cube.ext
    · funext c
      change shiftVertex F.base a (-1) c / 2 = shiftVertex F.base a 0 c / 2
      by_cases h : a=c
      · subst c; simp [shiftVertex]; omega
      · simp [shiftVertex,h]
    · rfl
  simp only [subdivide_two_coeff,he,aligned_parents_iff]

private theorem faceSum_unaligned {d k : ℕ} {G : Type*} [AddCommGroup G] (w : G → ℝ) (hw : w 0=0)
    (R : Chain d (k+1) G) (F : Cube d k) (a : Fin d) (ha : a ∉ activeAxes F) (hz : F.base a%2 ≠ 0) :
    faceSum w (subdivide 2 R) F = 2*w (subdivide 2 R (parentCell F a ha false)) := by
  unfold faceSum
  rw [Fintype.sum_eq_single a]
  · rw [dite_eq_right ha,parent_middle R F a ha hz,two_mul]
  · intro b hba
    by_cases hb : b ∈ activeAxes F
    · simp [hb]
    · have hn (u : Bool) : ¬aligned (parentCell F b hb u) := fun h =>
        hz ((aligned_parents_iff F b hb u).mp h a (by simp [Ne.symm hba,ha]))
      simp only [dite_eq_right hb,subdivide_two_coeff,ite_eq_right (hn _),hw,add_zero]

theorem beta_subdivide_two {d k : ℕ} {G : Type*} [NormedAddCommGroup G] (R : Chain d (k+1) G) (F : Cube d k) :
    beta (subdivide 2 R) F = if aligned F then beta R (ancestor F) else 0 := by
  by_cases h : aligned F
  · simp only [ite_eq_left h,beta_faceSum,faceSum_subdivide_aligned _ R h]
  · rw [ite_eq_right h]
    simp only [aligned,not_forall] at h
    obtain ⟨a,h⟩ := h
    push Not at h
    obtain ⟨ha,hz⟩ := h
    rw [beta_faceSum,faceSum_unaligned _ (by simp) R F a ha hz,faceSum_unaligned _ norm_zero R F a ha hz]
    ring_nf

theorem beta_off {d k : ℕ} {G : Type*} [NormedAddCommGroup G] (R : Chain d (k+1) G) {F : Cube d k} (h : F ∉ allFaces R) :
    beta R F = 0 := by
  have he : incident R F = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun Q hQ =>
    h (Finset.mem_biUnion.mpr ⟨Q,(Finset.mem_filter.mp hQ).1,(Finset.mem_filter.mp hQ).2⟩))
  simp [beta,he]

def betaChain {d k : ℕ} {G : Type*} [NormedAddCommGroup G] (R : Chain d (k+1) G) : Chain d k ℝ :=
  Finsupp.onFinset (allFaces R) (beta R) (fun _ h => by_contra fun h' => h (beta_off R h'))

@[simp] theorem betaChain_apply {d k : ℕ} {G : Type*} [NormedAddCommGroup G] (R : Chain d (k+1) G) (F : Cube d k) :
    betaChain R F = beta R F := rfl

theorem aug_betaChain {d k : ℕ} {G : Type*} [NormedAddCommGroup G] (R : Chain d (k+1) G) :
    aug (betaChain R) = branching 1 R := by
  have hs : (betaChain R).support ⊆ allFaces R := fun F h => by_contra fun hn =>
    Finsupp.mem_support_iff.mp h (beta_off R hn)
  simp only [branching,one_pow,one_mul]
  exact (betaChain R).sum_of_support_subset hs (fun _ a => a) (by simp)

theorem branching_subdivide_two {d k : ℕ} {G : Type*} [NormedAddCommGroup G] (R : Chain d (k+1) G) :
    branching 1 (subdivide 2 R) = (2:ℝ)^k*branching 1 R := by
  have he : betaChain (subdivide 2 R) = subdivide 2 (betaChain R) := by
    ext F; simp only [betaChain_apply,subdivide_two_coeff,beta_subdivide_two]
  rw [← aug_betaChain,he,aug_subdivide,aug_betaChain,Nat.cast_ofNat]

theorem scale_branching {d k : ℕ} {G : Type*} [NormedAddCommGroup G] (mesh : ℝ) (R : Chain d (k+1) G) :
    branching mesh R = mesh^k*branching 1 R := by simp [branching]

theorem scale_weighted {d k : ℕ} {G : Type*} [Zero G] (w : G → ℝ) (mesh : ℝ) (R : Chain d k G) :
    weightedMass w mesh R = mesh^k*weightedMass w 1 R := by simp [weightedMass]

theorem proposition3_6 : Challenge.proposition3_6 := by
  intro d k j R hb
  let Y := fun δ => coarsen δ R
  let w : Circle → ℝ := fun x => V ‖x‖
  have H := partial_penalty R hb Finset.univ
  simp only [partialPush_univ] at H
  have hb' (S : Chain d (k+1) Circle) : unitPenalty S = (k+1 : ℝ)*weightedMass w 1 S - branching 1 S := by
    linarith [unitPenalty_balance S]
  simp_rw [hb',weighted_subdivide w (by simp [w]),branching_subdivide_two] at H
  simp only [average_sub,average_mul] at H
  let b := average (fun δ => branching 1 (Y δ))
  let m := average (fun δ => weightedMass w 1 (Y δ))
  change _*(_*m) - _*b ≤ _ at H
  let h : ℝ := 2^j
  have hpos : 0 ≤ h^(k+1) := by dsimp [h]; positivity
  have step : branching 1 R ≤ 2^k * b + (k+1 : ℝ)*(weightedMass w 1 R-2^(k+1)*m) := by linarith
  have hs := mul_le_mul_of_nonneg_left step hpos
  have hsucc : (2:ℝ)^(j+1) = 2*h := by simp [h,pow_succ']
  change h*branching h R ≤ average (fun δ => h*branching (2^(j+1)) (Y δ)) +
    (k+1 : ℝ)*(weightedMass w h R-average (fun δ => weightedMass w (2^(j+1)) (Y δ)))
  rw [hsucc,scale_branching h,scale_weighted w h]
  simp_rw [scale_branching (2*h),scale_weighted w (2*h)]
  simp only [average_mul,mul_pow]
  change h*(h^k*branching 1 R) ≤ h*((2^k*h^k)*b)+(k+1 : ℝ)*(h^(k+1)*weightedMass w 1 R-(2^(k+1)*h^(k+1))*m)
  rw [pow_succ h] at hs ⊢
  linarith

theorem proposition3_1 : Challenge.proposition3_1 := lifting_up_to_two_of_branching proposition3_6

theorem lifting_of_young (hy : Intermediate.youngModTwo) : Challenge.theorem1_5 :=
  lifting_of_half_lifting proposition3_1 hy

theorem cubical_filling_of_young (hy : Intermediate.youngModTwo) : Challenge.theorem1_4 :=
  filling_of_lifting (lifting_of_young hy)

end FIFN
