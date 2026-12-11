module

public import FIFN.Proofs.Young.Groups

/-! # Projection onto coordinate axes and inclusion at height zero

The increasing order on the base axes preserves the boundary signs.
A transverse cube projects to zero. Its two potentially surviving
facets have the same projection and opposite coefficients.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

variable {d m p : ℕ} (J : Fin m ↪o Fin d) {G H : Type*} [AddCommGroup G] [AddCommGroup H]

def baseSlot (a : Fin d) (ha : a ∈ axes J) : Fin m := axisSlot ⟨0,J⟩ a ha

theorem baseSlot_spec (a : Fin d) (ha : a ∈ axes J) : J (baseSlot J a ha) = a :=
  dir_axisSlot ⟨0,J⟩ a ha

def includeCube (Q : Cube m p) : Cube d p :=
  ⟨fun a => if ha : a ∈ axes J then Q.base (baseSlot J a ha) else 0, Q.dir.trans J⟩

@[simp] theorem includeCube_base (Q : Cube m p) (t : Fin m) :
    (includeCube J Q).base (J t) = Q.base t := by
  have h := mem_axes J t
  simp [includeCube, h, J.injective (baseSlot_spec J _ h)]

theorem includeCube_off (Q : Cube m p) {a : Fin d} (ha : a ∉ axes J) :
    (includeCube J Q).base a = 0 := dite_eq_right ha

theorem includeCube_axes (Q : Cube m p) : activeAxes (includeCube J Q) ⊆ axes J := by
  intro a ha
  obtain ⟨i,rfl⟩ := axis_index _ ha
  exact mem_axes J (Q.dir i)

theorem includeCube_face (Q : Cube m (p+1)) (i : Fin (p+1)) (b : Bool) :
    includeCube J (Q.face i b) = (includeCube J Q).face i b := by
  refine Cube.ext ?_ rfl
  funext a
  change _ = (includeCube J Q).base a + if b = true ∧ a = J (Q.dir i) then 1 else 0
  by_cases ha : a ∈ axes J
  · obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp ha
    rw [includeCube_base, includeCube_base]
    simp [Cube.face, J.injective.eq_iff]
  · have hn : a ≠ J (Q.dir i) := fun e => ha (e.symm ▸ mem_axes J _)
    simp [includeCube_off J _ ha, hn]

def projectCube (Q : Cube d p) (h : activeAxes Q ⊆ axes J) : Cube m p where
  base := site J Q
  dir := OrderEmbedding.ofStrictMono
    (fun i => baseSlot J (Q.dir i) (h (mem_axes Q.dir i))) (by
      intro i j hij
      apply J.lt_iff_lt.mp
      rw [baseSlot_spec, baseSlot_spec]
      exact Q.dir.strictMono hij)

@[simp] theorem projectCube_dir (Q : Cube d p) (h : activeAxes Q ⊆ axes J) (i : Fin p) :
    J ((projectCube J Q h).dir i) = Q.dir i := baseSlot_spec J _ (h (mem_axes Q.dir i))

theorem projectCube_include (Q : Cube m p) :
    projectCube J (includeCube J Q) (includeCube_axes J Q) = Q := by
  refine Cube.ext (funext (includeCube_base J Q)) (DFunLike.ext _ _ fun i => ?_)
  exact J.injective (projectCube_dir J _ _ i)

private theorem projectCube_face (Q : Cube d (p+1)) (h : activeAxes Q ⊆ axes J)
    (i : Fin (p+1)) (b : Bool) (hf : activeAxes (Q.face i b) ⊆ axes J) :
    projectCube J (Q.face i b) hf = (projectCube J Q h).face i b := by
  refine Cube.ext ?_ (DFunLike.ext _ _ fun j => ?_)
  · funext a
    have eq : J a = Q.dir i ↔ a = (projectCube J Q h).dir i := by
      rw [← J.injective.eq_iff, projectCube_dir]
    change Q.base (J a) + (if b = true ∧ J a = Q.dir i then 1 else 0) =
      Q.base (J a) + (if b = true ∧ a = (projectCube J Q h).dir i then 1 else 0)
    simp only [eq]
  · apply J.injective
    exact (projectCube_dir J _ hf j).trans (projectCube_dir J Q h (i.succAbove j)).symm

def baseInclude : Chain m p G →+ Chain d p G :=
  Finsupp.mapDomain.addMonoidHom (includeCube J)

def baseProject : Chain d p G →+ Chain m p G :=
  Finsupp.liftAddHom fun Q =>
    if h : activeAxes Q ⊆ axes J then Finsupp.singleAddHom (projectCube J Q h) else 0

@[simp] theorem baseInclude_single (Q : Cube m p) (x : G) :
    baseInclude J (Finsupp.single Q x) = Finsupp.single (includeCube J Q) x :=
  Finsupp.mapDomain_single

theorem baseProject_single (Q : Cube d p) (x : G) :
    baseProject J (Finsupp.single Q x) =
      if h : activeAxes Q ⊆ axes J then Finsupp.single (projectCube J Q h) x else 0 := by
  rw [baseProject, Finsupp.liftAddHom_apply_single]
  split <;> rfl

theorem baseProject_transverse {Q : Cube d p} {a : Fin d}
    (ha : a ∉ axes J) (hq : a ∈ activeAxes Q) (x : G) :
    baseProject J (Finsupp.single Q x) = 0 :=
  (baseProject_single J Q x).trans (dite_eq_right (fun h => ha (h hq)))

@[simp] theorem baseProject_include (T : Chain m p G) : baseProject J (baseInclude J T) = T := by
  induction T using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb => simp [ha,hb]
  | single Q x => rw [baseInclude_single,baseProject_single,dite_eq_left (includeCube_axes J Q),
      projectCube_include]

theorem boundary_baseInclude (T : Chain m (p+1) G) :
    boundary (baseInclude J T) = baseInclude J (boundary T) := by
  induction T using Finsupp.induction_linear with
  | zero => simp [boundary]
  | add _ _ ha hb => simp [ha,hb]
  | single => simp [cellBoundary,map_sum,includeCube_face]

private theorem project_opposite (Q : Cube d (p+1)) (a : Fin d) (ha : a ∈ activeAxes Q)
    (hn : a ∉ axes J) (x : G) :
    baseProject J (Finsupp.single (faceAt Q a ha true) x) =
      baseProject J (Finsupp.single (faceAt Q a ha false) x) := by
  rw [baseProject_single,baseProject_single]
  split <;> rename_i ht <;> split <;> rename_i hf
  · congr 1
    refine Cube.ext ?_ (DFunLike.ext _ _ fun i => J.injective ?_)
    · funext t
      have ne : a ≠ J t := fun e => hn (e.symm ▸ mem_axes J t)
      simp [projectCube,site,shiftVertex,ne]
    · rw [projectCube_dir,projectCube_dir]
      rfl
  · simp only [faceAt_axes] at ht hf
    contradiction
  · simp only [faceAt_axes] at ht hf
    contradiction
  · rfl

theorem boundary_baseProject (T : Chain d (p+1) G) :
    boundary (baseProject J T) = baseProject J (boundary T) := by
  induction T using Finsupp.induction_linear with
  | zero => simp [boundary]
  | add _ _ ha hb => simp [ha,hb]
  | single Q x =>
    rw [baseProject_single,boundary_single]
    split
    next h =>
      rw [boundary_single,cellBoundary,cellBoundary,map_sum]
      apply Finset.sum_congr rfl
      rintro ⟨i,b⟩ _
      have hf : activeAxes (Q.face i b) ⊆ axes J := by
        rw [Cube.axes_face]
        exact (Finset.erase_subset _ _).trans h
      rw [baseProject_single, dite_eq_left hf, projectCube_face J Q h]
    next h =>
      obtain ⟨a,ha,hn⟩ := Finset.not_subset.mp h
      rw [← boundaryHom_apply,map_zero,cellBoundary_axes,map_sum]
      symm
      apply Finset.sum_eq_zero
      intro c hc
      rw [axisFaceTerm, dite_eq_left hc, map_sub]
      by_cases he : c = a
      · subst c
        rw [project_opposite J Q a ha hn, sub_self]
      · have hit (b : Bool) : a ∈ activeAxes (faceAt Q c hc b) := by simp [ha,Ne.symm he]
        rw [baseProject_transverse J hn (hit true),baseProject_transverse J hn (hit false),sub_self]

theorem mapCoeff_baseInclude (f : G →+ H) (T : Chain m p G) :
    mapCoeff f (baseInclude J T) = baseInclude J (mapCoeff f T) := by
  induction T using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb => simp [ha,hb]
  | single => simp

theorem mapCoeff_baseProject (f : G →+ H) (T : Chain d p G) :
    mapCoeff f (baseProject J T) = baseProject J (mapCoeff f T) := by
  induction T using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb => simp [ha,hb]
  | single Q x =>
    rw [mapCoeff_single, baseProject_single, baseProject_single]
    split <;> simp

variable {M : Type*} [AddCommMonoid M] (R : Chain d p G →+ M)

/-- Two cubes over the same base differ by finitely many transverse slides. -/
theorem same_of_slide
    (hs : ∀ a, a ∉ axes J → ∀ n Q x, R (Finsupp.single (slide Q a n) x) = R (Finsupp.single Q x))
    (Q P : Cube d p) (_ : activeAxes Q ⊆ axes J) (he : Q.dir = P.dir)
    (hb : ∀ t, Q.base (J t) = P.base (J t)) (x : G) :
    R (Finsupp.single Q x) = R (Finsupp.single P x) := by
  let F (s : Finset (Fin d)) := withBase Q (fun a => if a ∈ s then P.base a else Q.base a)
  have step (s : Finset (Fin d)) (h : s ⊆ (axes J)ᶜ) :
      R (Finsupp.single Q x) = R (Finsupp.single (F s) x) := by
    induction s using Finset.induction_on with
    | empty => simp [F,withBase]
    | insert a s ha ih =>
      have hn := Finset.mem_compl.mp (h (Finset.mem_insert_self a s))
      have eq : F (insert a s) = slide (F s) a (P.base a - Q.base a) := by
        refine Cube.ext ?_ rfl
        funext c
        by_cases e : a = c
        · subst c
          simp [F,slide,withBase,shiftVertex,ha]
        · simp [F,slide,withBase,shiftVertex,e,Ne.symm e]
      rw [eq, hs a hn]
      exact ih ((Finset.subset_insert a s).trans h)
  have last : F (axes J)ᶜ = P := by
    refine Cube.ext ?_ he
    funext a
    by_cases h : a ∈ axes J
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
      simp [F,withBase,mem_axes,hb]
    · simp [F,withBase,h]
  exact last ▸ step _ (Finset.Subset.refl _)

/-- An additive map that ignores transverse directions factors through
coordinate projection. Its restriction to the base determines it. -/
theorem factor_baseProject
    (kill : ∀ (Q : Cube d p) a, a ∉ axes J → a ∈ activeAxes Q → ∀ x, R (Finsupp.single Q x) = 0)
    (same : ∀ (Q P : Cube d p), activeAxes Q ⊆ axes J → Q.dir = P.dir →
      (∀ t, Q.base (J t) = P.base (J t)) → ∀ x, R (Finsupp.single Q x) = R (Finsupp.single P x))
    (T : Chain d p G) : R (baseInclude J (baseProject J T)) = R T := by
  induction T using Finsupp.induction_linear with
  | zero => simp
  | add _ _ ha hb => simp [ha,hb]
  | single Q x =>
    rw [baseProject_single]
    split
    next h =>
      rw [baseInclude_single]
      exact (same Q _ h (DFunLike.ext _ _ fun i => (projectCube_dir J Q h i).symm)
        (fun t => (includeCube_base J (projectCube J Q h) t).symm) x).symm
    next h =>
      obtain ⟨a,ha,hn⟩ := Finset.not_subset.mp h
      rw [kill Q a hn ha, map_zero, map_zero]

end FIFN.Young
