module

public import FIFN.Proofs.Young.Fibres

/-! # Restriction to a transverse dyadic block

Keep cubes whose transverse coordinates lie entirely in one fibre of
the iterated rounding map. Every new boundary face touches a discarded
cube crossing a cut. Counting cuts in all active directions gives one
bound that works simultaneously for every choice of axes and block.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

variable {d p k n : ℕ}

/-- The transverse block of the lower vertex, ignoring the axes in `I`. -/
def label (σ : Fin n → Shift d) (I : Finset (Fin d)) (Q : Cube d p) : Fin d → ℤ :=
  fun a => if a ∈ I then 0 else idx σ a (Q.base a)

/-- Both ends of every transverse edge must lie in the same block. -/
def inBlock (σ : Fin n → Shift d) (I : Finset (Fin d)) (w : Fin d → ℤ)
    (Q : Cube d p) : Prop :=
  label σ I Q = w ∧ ∀ i, Q.dir i ∉ I →
    idx σ (Q.dir i) (Q.base (Q.dir i) + 1) = idx σ (Q.dir i) (Q.base (Q.dir i))

def blockChain (σ : Fin n → Shift d) (I : Finset (Fin d)) (w : Fin d → ℤ)
    (T : Chain d p (ZMod 2)) : Chain d p (ZMod 2) :=
  T.filter (inBlock σ I w)

theorem block_subset (σ : Fin n → Shift d) (I : Finset (Fin d)) (w : Fin d → ℤ)
    (T : Chain d p (ZMod 2)) : (blockChain σ I w T).support ⊆ T.support := by
  rw [blockChain, Finsupp.support_filter]
  exact Finset.filter_subset _ _

/-- Count each occupied cube at most once, even if it crosses several cuts. -/
def cutCount (σ : Fin n → Shift d) (T : Chain d p (ZMod 2)) : ℕ :=
  (T.support.filter fun Q => ∃ i,
    idx σ (Q.dir i) (Q.base (Q.dir i) + 1) ≠ idx σ (Q.dir i) (Q.base (Q.dir i))).card

private theorem face_label {σ : Fin n → Shift d} {I : Finset (Fin d)}
    {Q : Cube d (k+1)} {F : Cube d k} (hF : F ∈ Q.faces)
    (h : ∀ i, Q.dir i ∉ I →
      idx σ (Q.dir i) (Q.base (Q.dir i) + 1) = idx σ (Q.dir i) (Q.base (Q.dir i))) :
    label σ I F = label σ I Q := by
  obtain ⟨⟨i,b⟩,_,rfl⟩ := Finset.mem_image.mp hF
  funext a
  by_cases ha : a = Q.dir i
  · subst a
    by_cases hi : Q.dir i ∈ I
    · simp [label, hi]
    · cases b <;> simp [label, Cube.face, hi, h i hi]
  · simp [label, Cube.face, ha]

/-- Every new boundary face sees an included and an excluded cube. Since
the included cube gives the face label `w`, the excluded cube must cross a cut. -/
theorem block_boundary (σ : Fin n → Shift d) (I : Finset (Fin d)) (w : Fin d → ℤ)
    (T : Chain d (k+1) (ZMod 2)) :
    (boundary (blockChain σ I w T)).support.card ≤
      (boundary T).support.card + 2 * (k+1) * cutCount σ T := by
  let S := T.support.filter fun Q => ∃ i,
    idx σ (Q.dir i) (Q.base (Q.dir i) + 1) ≠ idx σ (Q.dir i) (Q.base (Q.dir i))
  have sub : (boundary (blockChain σ I w T)).support ⊆
      (boundary T).support ∪ S.biUnion Cube.faces := by
    intro F hF
    apply Finset.mem_union.mpr
    refine or_iff_not_imp_left.mpr fun hn => ?_
    have hz := Finsupp.notMem_support_iff.mp hn
    have hi := Finsupp.mem_support_iff.mp hF
    have ho : boundary (T - blockChain σ I w T) F ≠ 0 := by
      simpa [hz] using hi
    obtain ⟨Q,hQ,hQF⟩ := exists_incident_of_boundary _ hi
    obtain ⟨P,hP,hPF⟩ := exists_incident_of_boundary _ ho
    rw [blockChain, Finsupp.support_filter, Finset.mem_filter] at hQ
    have hp : ¬inBlock σ I w P := fun he =>
      Finsupp.mem_support_iff.mp hP (by simp [blockChain, he])
    have ht : P ∈ T.support := by simpa [blockChain, hp] using hP
    refine Finset.mem_biUnion.mpr ⟨P,Finset.mem_filter.mpr ⟨ht,?_⟩,hPF⟩
    by_contra! h
    exact hp ⟨(face_label hPF (I := I) (σ := σ) (fun i _ => h i)).symm.trans
      ((face_label hQF hQ.2.2).trans hQ.2.1), fun i _ => h i⟩
  rw [Nat.mul_comm (2 * (k+1))]
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (Finset.card_biUnion_le_card_mul S _ _
      (fun Q _ => (Cube.card_faces Q).le)) _))

theorem mean_sum {α β : Type*} [Fintype α] (S : Finset β) (f : α → β → ℝ) :
    average (fun a => ∑ b ∈ S, f a b) = ∑ b ∈ S, average (fun a => f a b) := by
  unfold average
  rw [Finset.sum_comm, Finset.sum_div]

/-- Sum the one-dimensional cut probability over the active edges. -/
theorem average_cut (T : Chain d p (ZMod 2)) (n : ℕ) :
    average (fun σ : Fin n → Shift d => (cutCount σ T : ℝ)) ≤
      (p:ℝ) * T.support.card / (2:ℝ)^n := by
  let c (σ : Fin n → Shift d) (Q : Cube d p) (i : Fin p) : ℝ :=
    if idx σ (Q.dir i) (Q.base (Q.dir i) + 1) ≠ idx σ (Q.dir i) (Q.base (Q.dir i))
    then 1 else 0
  calc
    _ ≤ average (fun σ => ∑ Q ∈ T.support, ∑ i, c σ Q i) := by
      apply average_mono
      intro σ
      rw [cutCount, ← Finset.sum_boole]
      apply Finset.sum_le_sum
      intro Q _
      have hn (i : Fin p) (_ : i ∈ Finset.univ) : 0 ≤ c σ Q i := by
        unfold c
        split <;> norm_num
      split
      next h =>
        obtain ⟨i,hi⟩ := h
        simpa [c,hi] using Finset.single_le_sum hn (Finset.mem_univ i)
      next => exact Finset.sum_nonneg hn
    _ ≤ ∑ _Q ∈ T.support, ∑ _i : Fin p, 1 / (2:ℝ)^n := by
      rw [mean_sum]
      apply Finset.sum_le_sum
      intro Q _
      rw [mean_sum]
      exact Finset.sum_le_sum fun i _ => idx_average d n (Q.dir i) (Q.base (Q.dir i))
    _ = _ := by simp; ring

/-- Round the centre with the same shifts. Every occupied label lies in
the product of the integer intervals of radius `L` about this label. -/
theorem label_count {d p n : ℕ} (σ : Fin n → Shift d) (I : Finset (Fin d))
    (T : Chain d p (ZMod 2)) (x : Fin d → ℤ) (L : ℕ)
    (h : ∀ Q ∈ T.support, ∀ a,
      x a - Q.base a ≤ (L:ℤ)*2^n ∧ Q.base a - x a ≤ (L:ℤ)*2^n) :
    (T.support.image (label σ I)).card ≤ (2*L+1)^d := by
  let y (a : Fin d) := if a ∈ I then 0 else idx σ a (x a)
  let S (a : Fin d) := Finset.Icc (y a - L) (y a + L)
  have sub : T.support.image (label σ I) ⊆ Fintype.piFinset S := by
    intro w hw
    obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hw
    refine Fintype.mem_piFinset.mpr fun a => Finset.mem_Icc.mpr ?_
    have := idx_near σ a (h Q hQ a)
    simp only [label, y]
    split <;> omega
  have card (a : Fin d) : (S a).card = 2*L+1 := by
    unfold S
    rw [Int.card_Icc]
    omega
  exact (Finset.card_le_card sub).trans (by simp [Fintype.card_piFinset, card])

end FIFN.Young
