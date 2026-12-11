module

public import FIFN.Proofs.Young.Vertical

/-! # Estimates for a single coordinate reset

By translation invariance we can start the cube at its target height.
Its own vertical prism then vanishes. Only the prisms on its boundary
remain, and their lengths are controlled by one-step height differences.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

variable {d p : ℕ} {G : Type*} [AddCommGroup G] {E : Type*} [NormedAddCommGroup E]
  (a : Fin d) (f : (Fin d → ℤ) → ℤ)

private theorem vertical_support {Q : Cube d p} {x : G} {F : Cube d (p+1)}
    (h : F ∈ (vertical a f (Finsupp.single Q x)).support) :
    activeAxes F = insert a (activeAxes Q) ∧ ∀ c, c ≠ a → F.base c = Q.base c := by
  by_contra hn
  have hz (z : ℤ) : prismCell a (slide Q a (z - Q.base a)) x F = 0 := by
    unfold prismCell
    split
    · rfl
    next ha =>
      apply Finsupp.single_eq_of_ne'
      rintro rfl
      apply hn
      refine ⟨by simp,fun c hc => ?_⟩
      simp [extrude, slide, withBase, shiftVertex, hc.symm]
  exact Finsupp.mem_support_iff.mp h (by simp only [vertical_single, Finsupp.sub_apply,
    Finsupp.finsetSum_apply, hz, Finset.sum_const_zero, sub_self])

theorem vertical_active {T : Chain d p G} {F : Cube d (p+1)}
    (h : F ∈ (vertical a f T).support) : a ∈ activeAxes F := by
  have ht : T = ∑ Q ∈ T.support, Finsupp.single Q (T Q) := T.sum_single.symm
  rw [Finsupp.mem_support_iff, ht, map_sum, Finsupp.finsetSum_apply] at h
  obtain ⟨Q,_,hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [(vertical_support a f (Finsupp.mem_support_iff.mpr hq)).1]
  exact Finset.mem_insert_self _ _

theorem l1_vertical_single (Q : Cube d p) (x : E) :
    l1 (vertical a f (Finsupp.single Q x)) ≤ |(Q.base a : ℝ) - f Q.base| * ‖x‖ := by
  let P (z : ℤ) := prismCell a (slide Q a (z - Q.base a)) x
  have bound (s : Finset ℤ) : l1 (∑ z ∈ s, P z) ≤ (s.card : ℝ) * ‖x‖ := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    apply (l1_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro z _
    unfold P prismCell
    by_cases e : coordRank (activeAxes Q) a % 2 = 0 <;> split <;> simp [paritySign,e]
  rw [vertical_single, sub_eq_add_neg]
  apply (l1_add_le _ _).trans
  rw [l1_neg]
  apply (add_le_add (bound _) (bound _)).trans
  rw [← add_mul, Int.card_Ico, Int.card_Ico]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  exact_mod_cast (show (((Q.base a - f Q.base).toNat : ℤ) + (f Q.base - Q.base a).toNat) ≤
    |Q.base a - f Q.base| by rw [le_abs]; omega)

variable (hf : ∀ v n, f (shiftVertex v a n) = f v)
include hf

private theorem target_eq (Q : Cube d p) :
    (slide Q a (f Q.base - Q.base a)).base a =
      f (slide Q a (f Q.base - Q.base a)).base := by
  simp only [slide, withBase, hf, shiftVertex, ite_true]
  omega

theorem reset_vertex (Q : Cube d 0) (x : G) :
    reset a f (Finsupp.single Q x) = Finsupp.single (slide Q a (f Q.base - Q.base a)) x := by
  rw [← reset_slide a f hf Q (f Q.base - Q.base a), reset_zero,
    vertical_single_target a f (target_eq a f hf Q), ← boundaryHom_apply, map_zero, sub_zero]

omit hf in
private theorem reset_target {Q : Cube d (p+1)} (he : Q.base a = f Q.base) (x : G) :
    reset a f (Finsupp.single Q x) =
      Finsupp.single Q x - ∑ u : Fin (p+1) × Bool,
        vertical a f (Finsupp.single (Q.face u.1 u.2) (signed u.1 u.2 x)) := by
  rw [reset_succ, vertical_single_target a f he, boundary_single, cellBoundary, map_sum,
    ← boundaryHom_apply, map_zero, zero_add]

omit hf in
private theorem reset_target_support {Q P : Cube d (p+1)} {x : G} (he : Q.base a = f Q.base)
    (h : P ∈ (reset a f (Finsupp.single Q x)).support) :
    P = Q ∨ ∃ (i : Fin (p+1)) (b : Bool),
      (Q.face i b).base a ≠ f (Q.face i b).base ∧
      activeAxes P = insert a (activeAxes (Q.face i b)) ∧
      ∀ c, c ≠ a → P.base c = (Q.face i b).base c := by
  rw [reset_target a f he] at h
  rcases Finset.mem_union.mp (Finsupp.support_sub h) with h | h
  · exact .inl (Finset.mem_singleton.mp (Finsupp.support_single_subset h))
  rw [Finsupp.mem_support_iff, Finsupp.finsetSum_apply] at h
  obtain ⟨⟨i,b⟩,_,hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine .inr ⟨i,b,?_,vertical_support a f (Finsupp.mem_support_iff.mpr hp)⟩
  intro e
  rw [vertical_single_target a f e] at hp
  exact hp rfl

theorem reset_near {Q : Cube d p} {x : G} {P : Cube d p}
    (h : P ∈ (reset a f (Finsupp.single Q x)).support) (c : Fin d) (hc : c ≠ a) :
    Q.base c ≤ P.base c ∧ P.base c ≤ Q.base c + 1 := by
  cases p with
  | zero =>
    rw [reset_vertex a f hf] at h
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h)]
    simp [slide, withBase, shiftVertex, hc.symm]
  | succ p =>
    rw [← reset_slide a f hf Q (f Q.base - Q.base a)] at h
    rcases reset_target_support a f (target_eq a f hf Q) h with rfl | ⟨i,b,_,_,base⟩
    · simp [slide, withBase, shiftVertex, hc.symm]
    · rw [base c hc]
      simp only [Cube.face, slide, withBase, shiftVertex, ite_eq_right hc.symm]
      split_ifs <;> omega

theorem reset_active {Q : Cube d p} {x : G} {P : Cube d p}
    (h : P ∈ (reset a f (Finsupp.single Q x)).support) {c : Fin d} (hne : c ≠ a)
    (hc : c ∈ activeAxes Q) (hfc : ∀ v n, f (shiftVertex v c n) = f v) :
    c ∈ activeAxes P := by
  cases p with
  | zero =>
    rw [reset_vertex a f hf] at h
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset h), axes_slide]
    exact hc
  | succ p =>
    let T := slide Q a (f Q.base - Q.base a)
    have ht : T.base a = f T.base := target_eq a f hf Q
    rw [← reset_slide a f hf Q (f Q.base - Q.base a)] at h
    rcases reset_target_support a f ht h with rfl | ⟨i,b,ne,axes,_⟩
    · exact hc
    rw [axes, Cube.axes_face, Finset.mem_insert, Finset.mem_erase]
    refine .inr ⟨?_,hc⟩
    intro eq
    apply ne
    have hb : (T.face i b).base = shiftVertex T.base c (if b then 1 else 0) := by
      funext j
      cases b <;> simp [Cube.face, shiftVertex, eq, eq_comm]
    rw [hb, hfc]
    simpa [shiftVertex, hne] using ht

omit hf in
private theorem face_height {L : ℕ} (hl : ∀ v w, |f v - f w| ≤ (L:ℤ) * gridDist v w)
    {Q : Cube d (p+1)} (ha : a ∉ activeAxes Q) (he : Q.base a = f Q.base)
    (i : Fin (p+1)) (b : Bool) :
    |((Q.face i b).base a : ℝ) - f (Q.face i b).base| ≤ L := by
  have ne : a ≠ Q.dir i := fun e => ha (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,e.symm⟩)
  have dist : gridDist Q.base (Q.face i b).base ≤ 1 := by
    apply gridDist_le_iff.mpr
    apply mem_latticeBox.mpr
    intro j
    simp only [Cube.face]
    split <;> omega
  have eq : (Q.face i b).base a = f Q.base := by simpa [Cube.face, ne] using he
  rw [eq]
  exact_mod_cast (hl _ _).trans ((mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr dist)
    (Int.natCast_nonneg L)).trans_eq (by simp))

theorem l1_reset_single {L : ℕ} (hl : ∀ v w, |f v - f w| ≤ (L:ℤ) * gridDist v w)
    (Q : Cube d p) (x : E) :
    l1 (reset a f (Finsupp.single Q x)) ≤ (1 + 2 * (p:ℝ) * L) * ‖x‖ := by
  cases p with
  | zero => simp [reset_vertex a f hf]
  | succ p =>
    by_cases ha : a ∈ activeAxes Q
    · rw [reset_parallel a f hf ha]
      simp only [l1_zero]
      positivity
    let T := slide Q a (f Q.base - Q.base a)
    have ht : T.base a = f T.base := target_eq a f hf Q
    rw [← reset_slide a f hf Q (f Q.base - Q.base a), reset_target a f ht, sub_eq_add_neg]
    apply (l1_add_le _ _).trans
    rw [l1_single, l1_neg]
    have h (u : Fin (p+1) × Bool) :
        l1 (vertical a f (Finsupp.single (T.face u.1 u.2) (signed u.1 u.2 x))) ≤ (L:ℝ) * ‖x‖ := by
      apply (l1_vertical_single a f _ _).trans
      rw [norm_signed]
      exact mul_le_mul_of_nonneg_right (face_height a f hl (Q := T) ha ht _ _) (norm_nonneg _)
    apply (add_le_add le_rfl ((l1_sum_le _ _).trans (Finset.sum_le_sum (fun u _ => h u)))).trans
    simp
    linarith

end FIFN.Young
