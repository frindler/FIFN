module

public import FIFN.Proofs.Slicing.CylinderBoundary
public import FIFN.Proofs.Slicing.CylinderSupport

/-! # The normal comparison competitor in Section 4.2 -/
@[expose] public section
noncomputable section
open scoped Classical ENNReal
open Set MeasureTheory
namespace FIFN.Euclidean

theorem normal_sub {d k} {R S : Functional d k} (hR : normal R) (hS : normal S) : normal (R-S) := by
  simpa [sub_eq_add_neg] using normal_add hR (normal_neg hS)

theorem mass_sub {d k} (R S : Functional d k) : mass (R-S) ≤ mass R + mass S := by
  simpa [sub_eq_add_neg] using mass_add R (-S)

theorem timeEmbed_normal {d k} (t : ℝ) {R : Functional d k} (hR : normal R) : normal (timeEmbed t R) := by
  have hc := timeEmbed_support_compact hR t
  have hf := ne_top_of_le_ne_top (mass_finite hR) (timeEmbed_mass_le t R)
  cases k with
  | zero => exact ⟨hc,hf⟩
  | succ k =>
    refine ⟨hc,hf,?_⟩
    rw [bdry_timeEmbed]
    exact ne_top_of_le_ne_top (mass_finite (normal_bdry hR)) (timeEmbed_mass_le t _)

theorem cylinder_normal {d k} {R : Functional d k} (hR : normal R) :
    normal (cylinder R (mass_finite hR)) := by
  refine ⟨cylinder_support_compact hR,ne_top_of_le_ne_top (mass_finite hR) (cylinder_mass_le ..),?_⟩
  have hE := mass_finite (normal_sub (timeEmbed_normal 1 hR) (timeEmbed_normal 0 hR))
  cases k with
  | zero => rwa [bdry_cylinder_zeroDegree]
  | succ k =>
    rw [bdry_cylinder _ hR]
    apply ne_top_of_le_ne_top _ (mass_sub _ _)
    exact ENNReal.add_ne_top.mpr ⟨hE,ne_top_of_le_ne_top (mass_finite (normal_bdry hR)) (cylinder_mass_le ..)⟩

theorem cylinder_sub {d k} {T S : Functional d k} (hT : normal T) (hS : normal S) :
    cylinder (T-S) (mass_finite (normal_sub hT hS)) =
      cylinder T (mass_finite hT) - cylinder S (mass_finite hS) := by
  ext ω
  exact intervalIntegral.integral_sub ((continuous_timeTest_eval T (mass_finite hT) _ ω).intervalIntegrable ..)
    ((continuous_timeTest_eval S (mass_finite hS) _ ω).intervalIntegrable ..)

theorem cylinder_normal_competitor {d k} (T : Functional d k) (hT : normal T)
    (R : Functional d (k+1)) (hR : normal R) :
    ∃ X : Functional (d+1) (k+1), normal X ∧
      bdry X = bdry (cylinder T (mass_finite hT)) ∧ mass X ≤ mass (T-bdry R) + 2*mass R := by
  let X := cylinder T (mass_finite hT) + bdry (cylinder R (mass_finite hR))
  refine ⟨X,normal_add (cylinder_normal hT) (normal_bdry (cylinder_normal hR)),by simp [X],?_⟩
  have he : X = cylinder (T-bdry R) (mass_finite (normal_sub hT (normal_bdry hR))) +
      (timeEmbed 1 R - timeEmbed 0 R) := by
    rw [cylinder_sub hT (normal_bdry hR)]
    unfold X
    rw [bdry_cylinder _ hR]
    abel
  rw [he]
  apply (mass_add _ _).trans
  apply add_le_add (cylinder_mass_le ..)
  exact (mass_sub _ _).trans (by simpa [two_mul] using add_le_add (timeEmbed_mass_le 1 R) (timeEmbed_mass_le 0 R))

end FIFN.Euclidean
