module

public import FIFN.Proofs.Cubical.FaceLoad

/-! # Unique parent and coefficient lookup in a dyadically subdivided grid -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace FIFN

def ancestor {d p : ℕ} (P : Cube d p) : Cube d p := withBase P (fun c => P.base c / 2)

def aligned {d p : ℕ} (P : Cube d p) := ∀ c, c ∉ activeAxes P → P.base c%2=0

def tileDigits {d p : ℕ} (P : Cube d p) (i : Fin p) : Fin 2 :=
  ⟨(P.base (P.dir i)%2).toNat,by omega⟩

@[simp] theorem axes_tile {d p m : ℕ} (Q : Cube d p) (t : Fin p → Fin m) : activeAxes (tile m Q t) = activeAxes Q := rfl
@[simp] theorem axes_ancestor {d p : ℕ} (Q : Cube d p) : activeAxes (ancestor Q) = activeAxes Q := rfl

theorem tile_on_axis {d p m : ℕ} (Q : Cube d p) (t : Fin p → Fin m) (i : Fin p) :
    (tile m Q t).base (Q.dir i) = (m : ℤ)*Q.base (Q.dir i) + (t i : ℤ) := by
  simp [tile,Q.dir.injective.eq_iff]

theorem tile_off_axis {d p m : ℕ} (Q : Cube d p) (t : Fin p → Fin m) (c : Fin d) (hc : c ∉ activeAxes Q) :
    (tile m Q t).base c = (m : ℤ)*Q.base c := by
  have he i : Q.dir i ≠ c := fun h => hc (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,h⟩)
  simp [tile,he]

theorem aligned_tile {d p : ℕ} (Q : Cube d p) (t : Fin p → Fin 2) : aligned (tile 2 Q t) := by
  intro c hc
  rw [tile_off_axis Q t c hc]; norm_num

@[simp] theorem ancestor_tile {d p : ℕ} (Q : Cube d p) (t : Fin p → Fin 2) : ancestor (tile 2 Q t) = Q := by
  apply Cube.ext
  · funext c
    change (tile 2 Q t).base c / 2 = _
    by_cases h : c ∈ activeAxes Q
    · obtain ⟨i,rfl⟩ := axis_index Q h
      rw [tile_on_axis]; have := (t i).isLt; omega
    · rw [tile_off_axis Q t c h]; omega
  · rfl

@[simp] theorem digits_tile {d p : ℕ} (Q : Cube d p) (t : Fin p → Fin 2) : tileDigits (tile 2 Q t) = t := by
  funext i; apply Fin.ext
  change (((tile 2 Q t).base (Q.dir i))%2).toNat = (t i).val
  rw [tile_on_axis]; have := (t i).isLt; omega

theorem tile_ancestor {d p : ℕ} {P : Cube d p} (h : aligned P) : tile 2 (ancestor P) (tileDigits P) = P := by
  apply Cube.ext
  · funext c
    by_cases hc : c ∈ activeAxes P
    · obtain ⟨i,rfl⟩ := axis_index P hc
      rw [show (tile 2 (ancestor P) (tileDigits P)).base (P.dir i) = _ from tile_on_axis _ _ i]
      change (2:ℤ)*(P.base (P.dir i)/2) + ((P.base (P.dir i)%2).toNat : ℤ) = _; omega
    · rw [tile_off_axis (ancestor P) (tileDigits P) c hc]; change 2*(P.base c/2) = _; have := h c hc; omega
  · rfl

theorem subdivide_two_coeff {d p : ℕ} {G : Type*} [AddCommGroup G] (R : Chain d p G) (P : Cube d p) :
    subdivide 2 R P = if aligned P then R (ancestor P) else 0 := by
  induction R using Finsupp.induction_linear with
  | zero => simp
  | add X Y hx hy => by_cases h : aligned P <;> simp [h,hx,hy]
  | single Q x =>
    rw [subdivide_single,Finsupp.finsetSum_apply]
    by_cases h : aligned P
    · rw [ite_eq_left h]
      by_cases he : Q = ancestor P
      · subst Q
        rw [Finsupp.single_eq_same,Finset.sum_eq_single (tileDigits P),tile_ancestor h,Finsupp.single_eq_same]
        · intro t _ ht; exact Finsupp.single_eq_of_ne' (fun e => ht ((digits_tile _ t).symm.trans (congrArg tileDigits e)))
        · simp
      · rw [Finsupp.single_eq_of_ne' he]
        apply Finset.sum_eq_zero
        intro t _
        exact Finsupp.single_eq_of_ne' (fun e => he ((ancestor_tile _ _).symm.trans (congrArg ancestor e)))
    · rw [ite_eq_right h]
      apply Finset.sum_eq_zero
      intro t _; exact Finsupp.single_eq_of_ne' (fun e => h (e ▸ aligned_tile Q t))

def aug {d k : ℕ} : Chain d k ℝ →+ ℝ := Finsupp.liftAddHom (fun _ => AddMonoidHom.id _)

theorem aug_subdivide {d k : ℕ} (m : ℕ) (R : Chain d k ℝ) : aug (subdivide m R) = (m:ℝ)^k*aug R := by
  induction R using Finsupp.induction_linear with
  | zero => simp
  | add X Y hx hy => simp [hx,hy,mul_add]
  | single Q x => simp [aug,subdivide_single,map_sum]

theorem weighted_subdivide {d p : ℕ} {G : Type*} [AddCommGroup G] (w : G → ℝ) (hw : w 0=0) (R : Chain d p G) :
    weightedMass w 1 (subdivide 2 R) = (2:ℝ)^p*weightedMass w 1 R := by
  have he : (subdivide 2 R).mapRange w hw = subdivide 2 (R.mapRange w hw) := by
    ext P
    by_cases h : aligned P <;> simp [subdivide_two_coeff,h,hw]
  have haug (Y : Chain d p G) : aug (Y.mapRange w hw) = weightedMass w 1 Y := by
    simp only [weightedMass,one_pow,one_mul]
    exact Finsupp.sum_mapRange_index (by simp)
  rw [← haug,he,aug_subdivide,haug,Nat.cast_ofNat]

theorem aligned_parent {d k : ℕ} {F : Cube d k} (h : aligned F) (a : Fin d) (ha : a ∉ activeAxes F) (b : Bool) :
    aligned (parentCell F a ha b) := by
  intro c hc
  rw [parent_axes] at hc
  have hn : a ≠ c := fun e => hc (e ▸ Finset.mem_insert_self _ _)
  have h' : c ∉ activeAxes F := fun e => hc (Finset.mem_insert_of_mem e)
  simpa [parentCell,slide,withBase,extrude,shiftVertex,hn] using h c h'

theorem ancestor_parent {d k : ℕ} {F : Cube d k} (h : aligned F) (a : Fin d) (ha : a ∉ activeAxes F) (b : Bool) :
    ancestor (parentCell F a ha b) = parentCell (ancestor F) a ha b := by
  apply Cube.eq_of_base_axes
  · funext c
    change shiftVertex F.base a (if b then -1 else 0) c / 2 = shiftVertex (fun i => F.base i/2) a (if b then -1 else 0) c
    by_cases he : a=c
    · subst c; have := h a ha; cases b <;> simp [shiftVertex]; omega
    · simp [shiftVertex,he]
  · exact (parent_axes F a ha b).trans (parent_axes (ancestor F) a ha b).symm

theorem faceSum_subdivide_aligned {d k : ℕ} {G : Type*} [AddCommGroup G] (w : G → ℝ) (R : Chain d (k+1) G)
    {F : Cube d k} (h : aligned F) : faceSum w (subdivide 2 R) F = faceSum w R (ancestor F) := by
  unfold faceSum
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : a ∈ activeAxes F
  · simp [ha]
  · simp only [axes_ancestor,dite_eq_right ha,subdivide_two_coeff,ite_eq_left (aligned_parent h _ ha _),ancestor_parent h]
    simp [ha]

end FIFN
