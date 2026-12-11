module

public import FIFN.Proofs.Cubical.AxisBoundary
public import FIFN.Proofs.Cubical.BranchingEstimates

/-! # The incident coefficient mass at a face, expressed using its two cofaces in each transverse direction -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace FIFN

def parentCell {d k : ℕ} (F : Cube d k) (a : Fin d) (h : a ∉ activeAxes F) (lower : Bool) :=
  slide (extrude F a h) a (if lower then -1 else 0)

@[simp] theorem parent_axes {d k : ℕ} (F : Cube d k) (a : Fin d) (h : a ∉ activeAxes F) (b : Bool) :
    activeAxes (parentCell F a h b) = insert a (activeAxes F) := by simp [parentCell]

theorem parent_slide {d k : ℕ} (F : Cube d k) (a c : Fin d) (h : a ∉ activeAxes F) (b : Bool) (n : ℤ) :
    parentCell (slide F c n) a h b = slide (parentCell F a h b) c n := by
  apply Cube.eq_of_base_axes
  · exact shiftVertex_comm _ _ _ _ _
  · exact (parent_axes (slide F c n) a h b).trans (parent_axes F a h b).symm

theorem parent_face {d k : ℕ} (F : Cube d k) (a : Fin d) (h : a ∉ activeAxes F) (b : Bool) :
    faceAt (parentCell F a h b) a (by simp) b = F := by
  apply Cube.eq_of_base_axes
  · rw [faceAt_base]
    change shiftVertex (shiftVertex F.base a _) a _ = _
    cases b <;> simp [shiftVertex_add]
  · simp [h]

theorem parent_of_face {d k : ℕ} (Q : Cube d (k+1)) (i : Fin (k+1)) (b : Bool) :
    parentCell (Q.face i b) (Q.dir i) (by simp [Cube.axes_face]) b = Q := by
  apply Cube.eq_of_base_axes
  · change shiftVertex (Q.face i b).base (Q.dir i) _ = Q.base
    have h : (Q.face i b).base = shiftVertex Q.base (Q.dir i) (if b then 1 else 0) := by
      have hi : Q.dir i ∈ activeAxes Q := Finset.mem_image_of_mem _ (Finset.mem_univ _)
      simpa [faceAt] using faceAt_base Q _ hi b
    rw [h,shiftVertex_add]; cases b <;> simp
  · rw [parent_axes,Cube.axes_face]; exact Finset.insert_erase (Finset.mem_image_of_mem _ (Finset.mem_univ _))

theorem parent_injective {d k : ℕ} (F : Cube d k) : Function.Injective
    (fun u : {a : Fin d // a ∉ activeAxes F} × Bool => parentCell F u.1.1 u.1.2 u.2) := by
  rintro ⟨⟨a,ha⟩,b⟩ ⟨⟨c,hc⟩,e⟩ h
  have he := congrArg activeAxes h
  simp only [parent_axes] at he
  have hac : a=c := by have hm : a ∈ insert c (activeAxes F) := he ▸ Finset.mem_insert_self _ _; simpa [ha] using hm
  subst c
  have hh := congrArg (fun P => P.base a) h
  change shiftVertex F.base a (if b then -1 else 0) a = shiftVertex F.base a (if e then -1 else 0) a at hh
  cases b <;> cases e <;> simp_all [shiftVertex]

theorem face_iff_parent {d k : ℕ} (F : Cube d k) (Q : Cube d (k+1)) :
    F ∈ Q.faces ↔ ∃ u : {a : Fin d // a ∉ activeAxes F} × Bool, parentCell F u.1.1 u.1.2 u.2 = Q := by
  constructor
  · intro h
    obtain ⟨⟨i,b⟩,_,rfl⟩ := Finset.mem_image.mp h
    exact ⟨⟨⟨Q.dir i,by simp [Cube.axes_face]⟩,b⟩,parent_of_face Q i b⟩
  · rintro ⟨⟨⟨a,ha⟩,b⟩,rfl⟩
    refine Finset.mem_image.mpr ⟨⟨axisSlot (parentCell F a ha b) a (by simp),b⟩,Finset.mem_univ _,?_⟩
    exact parent_face F a ha b

def faceSum {d k : ℕ} {G : Type*} [Zero G] (w : G → ℝ) (R : Chain d (k+1) G) (F : Cube d k) :=
  ∑ a : Fin d, if h : a ∈ activeAxes F then 0 else
    w (R (parentCell F a h false)) + w (R (parentCell F a h true))

theorem faceSum_eq {d k : ℕ} {G : Type*} [Zero G] (w : G → ℝ) (hw : w 0 = 0) (R : Chain d (k+1) G) (F : Cube d k) :
    faceSum w R F = ∑ Q ∈ incident R F, w (R Q) := by
  let f := fun u : {a : Fin d // a ∉ activeAxes F} × Bool => parentCell F u.1.1 u.1.2 u.2
  have hs : incident R F ⊆ Finset.univ.image f := by
    intro Q hQ; obtain ⟨u,hu⟩ := (face_iff_parent F Q).mp (Finset.mem_filter.mp hQ).2
    exact Finset.mem_image.mpr ⟨u,Finset.mem_univ _,hu⟩
  have hz (Q) (hQ : Q ∈ Finset.univ.image f) (hn : Q ∉ incident R F) : w (R Q) = 0 := by
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp hQ
    have h := (face_iff_parent F Q).mpr ⟨u,hu⟩
    have h' : Q ∉ R.support := fun hr => hn (Finset.mem_filter.mpr ⟨hr,h⟩)
    rw [Finsupp.notMem_support_iff.mp h',hw]
  rw [Finset.sum_subset hs hz,Finset.sum_image (Set.injOn_of_injective (parent_injective F)),Fintype.sum_prod_type]
  unfold faceSum
  simp only [Fintype.sum_bool]
  let g := fun a : Fin d => if h : a ∈ activeAxes F then 0 else w (R (parentCell F a h false)) + w (R (parentCell F a h true))
  have hsplit := Fintype.sum_subtype_add_sum_subtype (fun a => a ∈ activeAxes F) g
  have hzero (x : {a : Fin d // a ∈ activeAxes F}) : g x = 0 := by simp [g,x.property]
  have hn (x : {a : Fin d // a ∉ activeAxes F}) : g x = w (R (parentCell F x x.property true)) + w (R (parentCell F x x.property false)) := by
    simp [g,x.property,add_comm]
  simpa only [hzero,hn,Finset.sum_const_zero,zero_add] using hsplit.symm

def load {d k : ℕ} {G : Type*} [NormedAddCommGroup G] (R : Chain d (k+1) G) (F : Cube d k) := faceSum (‖·‖) R F / 2

theorem load_nonneg {d k : ℕ} {G : Type*} [NormedAddCommGroup G] (R : Chain d (k+1) G) (F : Cube d k) : 0 ≤ load R F := by
  rw [load,faceSum_eq _ norm_zero]; positivity

theorem norm_parent_le_load {d k : ℕ} {G : Type*} [NormedAddCommGroup G] {R : Chain d (k+1) G} (hb : boundary R = 0)
    (F : Cube d k) (a : Fin d) (ha : a ∉ activeAxes F) (b : Bool) :
    ‖R (parentCell F a ha b)‖ ≤ load R F := by
  let Q := parentCell F a ha b
  by_cases h : R Q = 0
  · change ‖R Q‖ ≤ _; rw [h,norm_zero]; exact load_nonneg _ _
  have hf : F ∈ Q.faces := (face_iff_parent F Q).mpr ⟨⟨⟨a,ha⟩,b⟩,rfl⟩
  rw [load,faceSum_eq _ norm_zero]
  exact face_polygon R hb F Q (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h,hf⟩)

end FIFN
