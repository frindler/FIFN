module

public import FIFN.Proofs.Currents.SignedArea
public import FIFN.Proofs.Currents.CellProjection

/-! # Integer density of the projected part of a parametrized current -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical
open MeasureTheory Set Filter
namespace FIFN.Euclidean

def moment {d k} (Q : Cube d k) (f : E k → E d) (θ : E k → ℤ) (x : E k) : ℝ :=
  (θ x : ℝ) * coordinateForm Q (frame f x)

def paramArea {d k} (f : E k → E d) (θ : E k → ℤ) (x : E k) : ℝ :=
  |(θ x : ℝ)| * jacobian f x

theorem moment_bound {d k} (Q : Cube d k) (f : E k → E d) (θ : E k → ℤ) (x : E k) :
    |moment Q f θ x| ≤ paramArea f θ x := by
  simpa only [moment,paramArea,abs_mul] using
    mul_le_mul_of_nonneg_left (abs_projected_frame_le Q f x) (abs_nonneg (θ x : ℝ))

theorem moment_integrable {d k} (Q : Cube d k) {f : E k → E d} {θ : E k → ℤ}
    (hθ : Integrable (fun x => (θ x : ℝ))) (hA : Integrable (paramArea f θ)) :
    Integrable (moment Q f θ) :=
  hA.mono' (hθ.1.mul (measurable_frame_eval Q f).aestronglyMeasurable)
    (Eventually.of_forall (moment_bound Q f θ))

theorem projected_integer_density {d k} {h : ℝ} (hh : 0<h) (Q : Cube d k)
    {p : E d → ℝ} (hp : Measurable p) {f : E k → E d} {L} (hf : LipschitzWith L f)
    (θ : E k → ℤ) (hθ : Integrable (fun x => (θ x : ℝ))) (hA : Integrable (paramArea f θ)) :
    ∃ b : E k → ℤ, Integrable (fun y => (b y : ℝ)) ∧
      (∫ y, |(b y : ℝ)|) ≤ (h^k)⁻¹ * ∫ x, paramArea f θ x ∧
      ∀ (ψ : E k → ℝ), Measurable ψ → (∃ C : ℝ, ∀ y, |ψ y| ≤ C) →
        h^k * (∫ y, (b y : ℝ)*ψ y) =
          ∫ x, if p (f x)=1 then moment Q f θ x * ψ (cellProjection h Q (f x)) else 0 := by
  let g := cellProjection h Q ∘ f
  let s := {x | p (f x)=1}
  have hS : MeasurableSet s := measurableSet_eq_fun (hp.comp hf.continuous.measurable) measurable_const
  let a := s.indicator θ
  let m := s.indicator (moment Q f θ)
  have ha : (fun x => (a x : ℝ)) = s.indicator (fun x => (θ x : ℝ)) := by
    funext x; by_cases hx : x∈s <;> simp [a,hx]
  have hm := (moment_integrable Q hθ hA).indicator hS
  have hpos := pow_pos hh k
  have he : (fun x => (a x : ℝ)*jacDet g x) =ᵐ[volume] (fun x => (h^k)⁻¹ * m x) := by
    filter_upwards [hf.ae_differentiableAt] with x hx
    by_cases hxs : x∈s
    · have hd := scaled_det_frame hh Q f hx
      change h^k * jacDet g x = _ at hd
      simp only [a,m,indicator_of_mem hxs,moment,←hd]
      field_simp
    · simp [a,m,hxs]
  obtain ⟨L',hL'⟩ := cellProjection_lipschitz h Q
  obtain ⟨b,hb,hbm,hbt⟩ := signed_integer_area g (hL'.comp hf) a
    (ha ▸ (hθ.indicator hS).1) ((hm.const_mul _).congr he.symm)
  refine ⟨b,hb,hbm.trans ?_,?_⟩
  · have hmEq := integral_congr_ae (he.fun_comp abs)
    simp only [Function.comp_apply] at hmEq
    rw [hmEq]
    calc
      _ = (h^k)⁻¹ * ∫ x, |m x| := by
        simp only [abs_mul,abs_of_nonneg (inv_nonneg.mpr hpos.le),integral_const_mul]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hpos.le)
        apply integral_mono hm.abs hA
        intro x
        by_cases hx : x∈s
        · simpa [m,hx] using moment_bound Q f θ x
        · simpa [m,hx] using (abs_nonneg (moment Q f θ x)).trans (moment_bound Q f θ x)
  · intro ψ hψ hC
    rw [hbt ψ hψ hC,←integral_const_mul]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    change h^k * (((a x : ℝ)*jacDet g x) * ψ (g x)) = _
    rw [hx]
    by_cases hxs : x∈s
    · simp [m,hxs,show p (f x)=1 from hxs,g,←mul_assoc,hpos.ne']
    · simp [m,hxs,show p (f x)≠1 from hxs]

end FIFN.Euclidean
