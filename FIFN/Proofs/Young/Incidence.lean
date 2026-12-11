module

public import FIFN.Proofs.Young.Facets
public import FIFN.Proofs.Young.ParityCuts

/-! # Adjacent columns and the binary cubical boundary

Pair the boundary with an arbitrary function on facets. All occupied
coefficients are one, so the pairing simply sums the test on both faces
in each direction. The same addition expresses the boolean parity tests.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

variable {d k : ℕ}

/-- Cubical incidence against any binary test, including singleton tests. -/
theorem test_boundary (V : Chain d (k+1) (ZMod 2)) (f : Cube d k → ZMod 2) :
    ∑ F ∈ (boundary V).support, f F =
      ∑ Q ∈ V.support, ∑ j : Fin (k+1), (f (Q.face j false) + f (Q.face j true)) := by
  let test := Finsupp.liftAddHom fun F => AddMonoidHom.mulRight (f F)
  have one : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
  have pair : test (boundary V) = ∑ F ∈ (boundary V).support, f F := by
    change (∑ F ∈ (boundary V).support, boundary V F * f F) = _
    exact Finset.sum_congr rfl fun F hF => by
      rw [one _ (Finsupp.mem_support_iff.mp hF), one_mul]
  rw [← pair, boundary, Finsupp.sum, map_sum]
  apply Finset.sum_congr rfl
  intro Q hQ
  have sign (j : Fin (k+1)) (b : Bool) : signed j b (V Q) = 1 := by
    rw [one _ (Finsupp.mem_support_iff.mp hQ), signed]
    split <;> decide
  rw [cellBoundary, map_sum, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_bool, add_comm]
  simp [test, sign]

private def bit (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem bit_injective : Function.Injective bit := by
  intro a b
  cases a <;> cases b <;> decide

private theorem bit_xor (a b : Bool) : bit (xor a b) = bit a + bit b := by
  cases a <;> cases b <;> decide

private theorem bit_list {α : Type} (p : α → Bool) (xs : List α) :
    bit (ParityCuts.oddCount p xs) = (xs.map fun a => bit (p a)).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [ParityCuts.oddCount, bit_xor, ih, List.map_cons, List.sum_cons]

private theorem bit_oddCount {α : Type} (p : α → Bool) (s : Finset α) :
    bit (ParityCuts.oddCount p s.toList) = ∑ a ∈ s, bit (p a) := by
  rw [bit_list, Finset.sum_map_toList]

/-- Map the list so that equal contributions from different cubes keep
their multiplicities. -/
private theorem bit_oddCount_map {α β : Type} (p : β → Bool) (f : α → β) (s : Finset α) :
    bit (ParityCuts.oddCount p (s.toList.map f)) = ∑ a ∈ s, bit (p (f a)) := by
  rw [bit_list, List.map_map, Finset.sum_map_toList]
  rfl

/-- The list test on distinct heights is precisely odd cardinality. -/
theorem oddCount_toList_iff {α : Type} (p : α → Bool) (s : Finset α) :
    ParityCuts.oddCount p s.toList = true ↔ Odd (s.filter fun z => p z = true).card := by
  have hb (b : Bool) : b = true ↔ bit b ≠ 0 := by cases b <;> decide
  rw [hb, bit_oddCount, ← Nat.not_even_iff_odd, ← ZMod.natCast_eq_zero_iff_even,
    ← Finset.sum_boole]
  rfl

variable (J : Fin (k+1) ↪o Fin d) (i : Fin (k+1)) (y : Fin (k+1) → ℤ)
  (V : Chain d (k+1) (ZMod 2))

/-- Restrict a height test to the common base facet of `prevSite y i` and `y`. -/
private def facetTest (p : Height J → ZMod 2) (F : Cube d k) : ZMod 2 :=
  if F.dir = dropAxis J i ∧ site J F = y then p (heightOf J F) else 0

private theorem upper_site {Q : Cube d (k+1)} (hd : Q.dir = J) :
    site J (Q.face i true) = y ↔ site J Q = prevSite y i := by
  rw [funext_iff, funext_iff]
  apply forall_congr'
  intro a
  simp only [site, prevSite, Cube.face, hd, true_and, J.injective.eq_iff]
  omega

/-- A parallel cube contributes on the left or right. For a nonparallel
cube both endpoints contribute together whenever its projection matches. -/
private theorem face_pair (p : Height J → ZMod 2) (Q : Cube d (k+1)) (j : Fin (k+1)) :
    facetTest J i y p (Q.face j false) + facetTest J i y p (Q.face j true) =
    (if j = i then
      (if Q.dir = J ∧ site J Q = prevSite y i then p (heightOf J Q) else 0) +
      (if Q.dir = J ∧ site J Q = y then p (heightOf J Q) else 0)
     else 0) +
    (if Q.dir ≠ J ∧ dropAxis Q.dir j = dropAxis J i ∧ site J Q = y then
      p (endpoints J (Q,j)).1 + p (endpoints J (Q,j)).2 else 0) := by
  have dir (b : Bool) : (Q.face j b).dir = dropAxis Q.dir j := rfl
  have base : site J (Q.face j false) = site J Q := by funext a; simp [site, Cube.face]
  unfold facetTest
  rw [dir, dir, base]
  by_cases hd : Q.dir = J
  · have ht (b : Bool) : heightOf J (Q.face j b) = heightOf J Q := by
      funext a
      have hn : a.val ≠ Q.dir j := fun e => a.property (e.symm ▸ hd.symm ▸ mem_axes J j)
      simp [heightOf, Cube.face, hn]
    rw [ht, ht]
    by_cases hj : j = i
    · subst j
      simp [upper_site J i y hd, hd, add_comm]
    · simp [hd, (dropAxis_injective J).eq_iff, hj]
  · by_cases he : dropAxis Q.dir j = dropAxis J i
    · have ht : site J (Q.face j true) = site J Q := by
        funext a
        have hn : J a ≠ Q.dir j := fun e => transverse_of_drop he hd (e ▸ mem_axes J a)
        simp [site, Cube.face, hn]
      rw [ht]
      by_cases hs : site J Q = y <;> simp [hd, he, hs, endpoints]
    · simp [hd, he]

/-- The cubical boundary identity integrated against an arbitrary height
test. Each transverse cube occurs with the sum of its two endpoint tests. -/
theorem column_boundary (p : Height J → ZMod 2) :
    ∑ F ∈ defects J i y V, p (heightOf J F) =
      ((∑ z ∈ heights J V (prevSite y i), p z) + ∑ z ∈ heights J V y, p z) +
      ∑ e ∈ transverseFaces J i y V, (p (endpoints J e).1 + p (endpoints J e).2) := by
  rw [heights, heights, Finset.sum_image (height_injOn J V _),
    Finset.sum_image (height_injOn J V _)]
  simp only [defects, transverseFaces, column, Finset.sum_filter, Finset.sum_product]
  change (∑ F ∈ (boundary V).support, facetTest J i y p F) = _
  rw [test_boundary]
  simp only [face_pair, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- At one height, the two horizontal contributions are membership bits.
All sums here are modulo two, so coincident endpoints cancel in pairs. -/
theorem column_boundary_at (z : Height J) :
    (∑ F ∈ defects J i y V, if heightOf J F = z then (1 : ZMod 2) else 0) =
      ((if z ∈ heights J V (prevSite y i) then 1 else 0) +
       (if z ∈ heights J V y then 1 else 0)) +
      ∑ e ∈ transverseFaces J i y V,
        ((if (endpoints J e).1 = z then 1 else 0) +
         (if (endpoints J e).2 = z then 1 else 0)) := by
  simpa only [Finset.sum_ite_eq'] using
    column_boundary J i y V (fun x => if x = z then 1 else 0)

/-- The lists used by the shared-threshold bound retain one entry per
transverse cube and one per boundary defect. -/
def facetEdges := (transverseFaces J i y V).toList.map (endpoints J)

def facetDefects := (defects J i y V).toList.map (heightOf J)

/-- The two column parities differ by the transverse cuts and boundary
defects for any common test, even when V is not a cycle. -/
theorem column_incidence (p : Height J → Bool) :
    ParityCuts.incidenceAt (heights J V (prevSite y i)).toList (heights J V y).toList
      (facetEdges J i y V) (facetDefects J i y V) p := by
  unfold ParityCuts.incidenceAt facetEdges facetDefects
  apply bit_injective
  simp only [bit_xor, bit_oddCount, bit_oddCount_map]
  rw [column_boundary J i y V (fun z => bit (p z))]
  exact (show ∀ a b : ZMod 2, a = b + (a + b) by decide) _ _

/-- Pointwise parity at each individual height above the common facet. -/
theorem column_incidence_at (z : Height J) :
    ParityCuts.incidenceAt (heights J V (prevSite y i)).toList (heights J V y).toList
      (facetEdges J i y V) (facetDefects J i y V) (fun x => decide (x = z)) :=
  column_incidence J i y V _

end FIFN.Young
