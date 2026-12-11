module

public import FIFN.Proofs.Deformation.FaceLocalization

/-! # Real cellular representation and the fixed-mesh deformation theorem

Project each open face onto its active coordinates. Its projected boundary has
lower degree and lies on the intrinsic mesh walls. Induction represents that
boundary by a real cubical chain. In top dimension its compact filling is unique,
so the original current has a constant coefficient on the open face.
-/
@[expose] public section
noncomputable section
open scoped Classical NNReal
open Set
namespace FIFN.Euclidean

def skeletalBoundary {d : ℕ} (h : ℝ) : {p : ℕ} → Functional d p → Prop
  | 0, _ => True
  | k+1, T => support (bdry T) ⊆ meshSkeleton h k

/-- A compact normal real current on the p-skeleton whose boundary lies in the
(p−1)-skeleton is a finite real cubical chain at the same mesh. -/
theorem cubical_of_skeletal (p : ℕ) {d : ℕ} {h : ℝ} (hh : 0<h) (T : Functional d p)
    (hn : normal T) (hs : support T ⊆ meshSkeleton h p) (hb : skeletalBoundary h T) :
    ∃ A : Chain d p ℝ, T = chainCurrent h A := by
  induction p generalizing d with
  | zero => exact represents_of_vertex_support hh T hn hs
  | succ k ih =>
    obtain ⟨P,hP⟩ := represents_of_face_coefficients hh T hn hs (fun Q => by
      obtain ⟨U,hU,hB,hmatch⟩ := exists_face_projection hh Q T hn hs hb
      have hBB : skeletalBoundary h (bdry U) := by
        cases k with
        | zero => trivial
        | succ j =>
          change support (bdry (bdry U)) ⊆ _
          rw [bdry_bdry,support_zero]; exact empty_subset _
      obtain ⟨B,eB⟩ := ih (bdry U) (normal_bdry hU) hB hBB
      obtain ⟨A,eA⟩ := top_grid_filling_real hh U hU B eB
      refine ⟨A (intrinsicCube Q),fun ω hω => ?_⟩
      rw [hmatch ω hω,eA,chainCurrent_on_faceTube hh A (intrinsicCube Q) _ (tsupport_facePull ω hω),
        cubeEval_facePull])
    exact ⟨P,represents_unique hP (chainCurrent_represents h P)⟩

theorem skeletalRepresentation_proved : skeletalRepresentation := by
  intro d k _ ε hε T hn _ hs hb
  obtain ⟨A,e⟩ := cubical_of_skeletal (k+1) (h := (ε:ℝ)) (by exact_mod_cast hε) T hn hs hb
  exact ⟨A,e ▸ chainCurrent_represents ε A⟩

end FIFN.Euclidean

namespace FIFN

/-- Proposition 4.1 at every prescribed positive mesh, with real cubical
coefficients, integral boundary correction and mass and support bounds. -/
theorem proposition4_1_with_support : Challenge.deformationWithSupport :=
  Euclidean.proposition4_1_of_skeletalRepresentation Euclidean.skeletalRepresentation_proved

theorem proposition4_1 : Challenge.proposition4_1 := by
  intro d k hk
  obtain ⟨γ, hγ, h⟩ := proposition4_1_with_support d k hk
  refine ⟨γ, hγ, ?_⟩
  intro R ε hε hR hb
  obtain ⟨P, P', Q, X, hP, hQ, hX, he, mP, mQ, mb, mX, _⟩ := h R ε hε hR hb
  exact ⟨P, P', Q, X, hP, hQ, hX, he, mP, mQ, mb, mX⟩

end FIFN
