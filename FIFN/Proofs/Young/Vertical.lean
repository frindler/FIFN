module

public import FIFN.Proofs.Young.Groups

/-! # Moving a single coordinate to a prescribed height

Integrate the unit prism between the target and the original height.
Subtract its boundary and its value on the boundary from the identity.
The resulting chain map kills longitudinal cubes, so it is invariant
under translation along the axis.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

variable {d p : ℕ} {G : Type*} [AddCommGroup G]
  (a : Fin d) (f : (Fin d → ℤ) → ℤ)

/-- Sum with orientation over the integer interval from u to v. -/
def orientedSum (u v : ℤ) (g : ℤ → G) : G :=
  (∑ z ∈ Finset.Ico u v, g z) - ∑ z ∈ Finset.Ico v u, g z

private theorem orientedSum_step (u v : ℤ) (g : ℤ → G) :
    orientedSum u (v+1) g - orientedSum u v g = g v := by
  unfold orientedSum
  rcases le_or_gt u v with h | h
  · rw [← Finset.insert_Ico_right_eq_Ico_add_one h, Finset.sum_insert Finset.right_notMem_Ico,
      Finset.Ico_eq_empty_of_le h, Finset.Ico_eq_empty_of_le (show u ≤ v+1 by omega)]
    simp
  · rw [← Finset.insert_Ico_add_one_left_eq_Ico h, Finset.sum_insert (by simp),
      Finset.Ico_eq_empty_of_le h.le, Finset.Ico_eq_empty_of_le (show v+1 ≤ u by omega)]
    simp

/-- Sweep along a from the prescribed height to the cube's own height. -/
def vertical : Chain d p G →+ Chain d (p+1) G :=
  Finsupp.liftAddHom fun Q =>
    orientedSum (f Q.base) (Q.base a) fun z =>
      (unitPrismHom a).comp (Finsupp.singleAddHom (slide Q a (z - Q.base a)))

theorem vertical_single (Q : Cube d p) (x : G) :
    vertical a f (Finsupp.single Q x) =
      (∑ z ∈ Finset.Ico (f Q.base) (Q.base a), prismCell a (slide Q a (z - Q.base a)) x) -
      ∑ z ∈ Finset.Ico (Q.base a) (f Q.base), prismCell a (slide Q a (z - Q.base a)) x := by
  rw [vertical, Finsupp.liftAddHom_apply_single]
  simp [orientedSum, AddMonoidHom.finsetSum_apply]

theorem vertical_parallel {Q : Cube d p} (ha : a ∈ activeAxes Q) (x : G) :
    vertical a f (Finsupp.single Q x) = 0 := by
  simp [vertical_single, prismCell, ha]

theorem vertical_single_target {Q : Cube d p} (he : Q.base a = f Q.base) (x : G) :
    vertical a f (Finsupp.single Q x) = 0 := by
  rw [vertical_single, he, sub_self]

/-- The chain map obtained from the vertical homotopy, in every degree. -/
def reset : {p : ℕ} → Chain d p G →+ Chain d p G
  | 0 => AddMonoidHom.id _ - boundaryHom.comp (vertical a f)
  | _+1 => AddMonoidHom.id _ - (boundaryHom.comp (vertical a f) +
      (vertical a f).comp boundaryHom)

theorem reset_succ (T : Chain d (p+1) G) :
    reset a f T = T - (boundary (vertical a f T) + vertical a f (boundary T)) := rfl

theorem reset_zero (T : Chain d 0 G) : reset a f T = T - boundary (vertical a f T) := rfl

theorem vertical_identity (T : Chain d (p+1) G) :
    boundary (vertical a f T) + vertical a f (boundary T) = T - reset a f T := by
  rw [reset_succ, sub_sub_cancel]

theorem vertical_vertices (T : Chain d 0 G) :
    boundary (vertical a f T) = T - reset a f T := by
  rw [reset_zero, sub_sub_cancel]

theorem boundary_reset (T : Chain d (p+1) G) :
    boundary (reset a f T) = reset a f (boundary T) := by
  rw [reset_succ, boundary_sub, boundary_add, boundary_boundary, zero_add]
  cases p with
  | zero => rw [reset_zero]
  | succ => rw [reset_succ, boundary_boundary, map_zero, add_zero]

variable {H : Type*} [AddCommGroup H]

theorem mapCoeff_vertical (φ : G →+ H) (a : Fin d) (f : (Fin d → ℤ) → ℤ) (T : Chain d p G) :
    mapCoeff φ (vertical a f T) = vertical a f (mapCoeff φ T) := by
  induction T using Finsupp.induction_linear with
  | zero => simp
  | add _ _ h₁ h₂ => simp only [map_add,h₁,h₂]
  | single => simp only [mapCoeff_single, vertical_single, map_sub, map_sum, mapCoeff_prismCell]

theorem mapCoeff_reset (φ : G →+ H) (a : Fin d) (f : (Fin d → ℤ) → ℤ) (T : Chain d p G) :
    mapCoeff φ (reset a f T) = reset a f (mapCoeff φ T) := by
  cases p with
  | zero => rw [reset_zero, reset_zero, map_sub, ← boundary_mapCoeff, mapCoeff_vertical]
  | succ => rw [reset_succ, reset_succ, map_sub, map_add, ← boundary_mapCoeff,
      mapCoeff_vertical, mapCoeff_vertical, boundary_mapCoeff φ T]

private theorem vertical_end (hf : ∀ v n, f (shiftVertex v a n) = f v)
    (Q : Cube d (p+1)) (ha : a ∈ activeAxes Q) (b : Bool) (x : G) :
    vertical a f (Finsupp.single (faceAt Q a ha b) (paritySign (coordRank (activeAxes Q) a) x)) =
      orientedSum (f Q.base) (Q.base a + if b then 1 else 0)
        (fun z => Finsupp.single (slide Q a (z - Q.base a)) x) := by
  let t : ℤ := if b then 1 else 0
  have base : (faceAt Q a ha b).base a = Q.base a + t := by simp [shiftVertex,t]
  have cell (z : ℤ) :
      prismCell a (slide (faceAt Q a ha b) a (z - (Q.base a + t)))
        (paritySign (coordRank (activeAxes Q) a) x) =
      Finsupp.single (slide Q a (z - Q.base a)) x := by
    erw [← faceAt_slide, ← axes_slide Q a (z - (Q.base a + t)), prism_parallel_face, slide_slide]
    rw [show z - (Q.base a + t) + (if b then 1 else 0) = z - Q.base a by unfold t; omega]
  rw [vertical_single, base, faceAt_base, hf]
  simp only [cell, orientedSum]
  rfl

private theorem vertical_boundary_parallel (hf : ∀ v n, f (shiftVertex v a n) = f v)
    (Q : Cube d (p+1)) (ha : a ∈ activeAxes Q) (x : G) :
    vertical a f (cellBoundary Q x) = Finsupp.single Q x := by
  rw [cellBoundary_axes, map_sum, Finset.sum_eq_single_of_mem a ha]
  · rw [axisFaceTerm, dite_eq_left ha, map_sub, vertical_end a f hf, vertical_end a f hf]
    simp only [↓reduceIte, Bool.false_eq_true, add_zero]
    rw [orientedSum_step, sub_self, slide_zero]
  · intro b hb hne
    rw [axisFaceTerm,dite_eq_left hb,map_sub,vertical_parallel a f (by simp [ha,hne.symm]),
      vertical_parallel a f (by simp [ha,hne.symm]), sub_self]

theorem reset_parallel (hf : ∀ v n, f (shiftVertex v a n) = f v)
    {Q : Cube d p} (ha : a ∈ activeAxes Q) (x : G) :
    reset a f (Finsupp.single Q x) = 0 := by
  cases p with
  | zero => simp [Finset.card_eq_zero.mp (card_activeAxes Q)] at ha
  | succ =>
    rw [reset_succ, vertical_parallel a f ha, boundary_single, vertical_boundary_parallel a f hf Q ha]
    simp [boundary]

/-- The boundary of a longitudinal prism has two ends. A chain map
killing longitudinal cubes kills its sides too, so the ends agree.
This includes degree zero. -/
theorem slide_fixed_of_kills
    (F : ∀ {q : ℕ}, Chain d q G →+ Chain d q G)
    (hb : ∀ {q} (T : Chain d (q+1) G), boundary (F T) = F (boundary T))
    (hz : ∀ {q} (Q : Cube d q), a ∈ activeAxes Q → ∀ x : G, F (Finsupp.single Q x) = 0)
    (Q : Cube d p) (n : ℤ) (x : G) :
    F (Finsupp.single (slide Q a n) x) = F (Finsupp.single Q x) := by
  have step (P : Cube d p) :
      F (Finsupp.single (slide P a 1) x) = F (Finsupp.single P x) := by
    by_cases ha : a ∈ activeAxes P
    · rw [hz _ (by simpa using ha), hz _ ha]
    let E := extrude P a ha
    have hE : a ∈ activeAxes E := by simp [E]
    have h := (hb (Finsupp.single E (paritySign (coordRank (activeAxes E) a) x))).symm
    rw [hz _ hE, boundary_single, cellBoundary_axes, map_sum, Finset.sum_eq_single_of_mem a hE] at h
    · rw [axisFaceTerm,dite_eq_left hE,map_sub,paritySign_self] at h
      apply sub_eq_zero.mp
      simpa [E,faceAt_extrude_same,boundary] using h
    · intro b hb hne
      rw [axisFaceTerm,dite_eq_left hb,map_sub,hz _ (by simp [hE,hne.symm]),
        hz _ (by simp [hE,hne.symm]),sub_self]
  have next (m : ℤ) : F (Finsupp.single (slide Q a (m+1)) x) =
      F (Finsupp.single (slide Q a m) x) := by simpa only [slide_slide] using step (slide Q a m)
  induction n using Int.induction_on with
  | zero => rw [slide_zero]
  | succ m ih => rw [next, ih]
  | pred m ih =>
    have h := next (-(m:ℤ)-1)
    rw [sub_add_cancel] at h
    exact h.symm.trans ih

theorem reset_slide (hf : ∀ v n, f (shiftVertex v a n) = f v)
    (Q : Cube d p) (n : ℤ) (x : G) :
    reset a f (Finsupp.single (slide Q a n) x) = reset a f (Finsupp.single Q x) :=
  slide_fixed_of_kills a (fun {_} => reset a f) (fun {_} => boundary_reset a f)
    (fun {_} _ h => reset_parallel a f hf h) Q n x

end FIFN.Young
