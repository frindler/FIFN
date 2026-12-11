module

public import FIFN.Proofs.Slicing.ProductCoordinates
public import FIFN.Proofs.Currents.IntegerDensity

/-! # Integration of chart multiplicities on the unit time interval -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal
open MeasureTheory Filter Set
namespace FIFN.Euclidean

def unitTimeWindow (t : ℝ) : ℝ := (Ioc (0:ℝ) 1).indicator (fun _ => 1) t

theorem unitTimeWindow_integrable : Integrable unitTimeWindow :=
  (integrableOn_const (s := Ioc (0:ℝ) 1) (by simp)).integrable_indicator measurableSet_Ioc

theorem unitTimeWindow_integral : (∫ t, unitTimeWindow t) = 1 := by
  simp [unitTimeWindow,integral_indicator,measurableSet_Ioc,Measure.real,Real.volume_Ioc]

def slabLift {k} (F : E k → ℝ) (z : E (k+1)) : ℝ := unitTimeWindow (z 0) * F (spaceProj k z)

theorem slabLift_integrable {k} {F : E k → ℝ} (hF : Integrable F) : Integrable (slabLift F) := by
  have hi := unitTimeWindow_integrable.mul_prod hF
  exact ((timeSplit_volume k).integrable_comp_emb (timeSplit k).measurableEmbedding).mpr hi |>.congr
    (Eventually.of_forall fun z => by simp [Function.comp_apply,timeSplit_apply,slabLift])

theorem slabLift_integral {k} (F : E k → ℝ) : (∫ z, slabLift F z) = ∫ x, F x := by
  have H := (timeSplit_volume k).integral_comp' (fun y : ℝ × E k => unitTimeWindow y.1 * F y.2)
  simp only [timeSplit_apply] at H
  apply H.trans
  change (∫ y : ℝ × E k, unitTimeWindow y.1 * F y.2 ∂volume.prod volume) = _
  rw [integral_prod_mul,unitTimeWindow_integral,one_mul]

def slabWeight {k} (θ : E k → ℤ) (z : E (k+1)) : ℤ :=
  if z 0 ∈ Ioc (0:ℝ) 1 then θ (spaceProj k z) else 0

theorem cast_slabWeight {k} (θ : E k → ℤ) (z : E (k+1)) :
    (slabWeight θ z : ℝ) = slabLift (fun x => (θ x : ℝ)) z := by
  by_cases hz : z 0 ∈ Ioc (0:ℝ) 1 <;> simp [slabLift,slabWeight,unitTimeWindow,hz]

theorem ae_spaceProj {k} {P : E k → Prop} (hP : ∀ᵐ x ∂volume, P x) :
    ∀ᵐ z ∂volume, P (spaceProj k z) := by
  have H := (Measure.quasiMeasurePreserving_snd (μ := (volume : Measure ℝ)) (ν := (volume : Measure (E k)))).ae hP
  simpa only [timeSplit_apply] using (timeSplit_volume k).quasiMeasurePreserving.ae H

theorem productChart_area_ae {d k} {f : E k → E d} {L} (hf : LipschitzWith L f) (θ : E k → ℤ) :
    (fun z => |(slabWeight θ z : ℝ)| * jacobian (productChart f) z) =ᵐ[volume]
      slabLift (fun x => |(θ x : ℝ)| * jacobian f x) := by
  filter_upwards [ae_spaceProj hf.ae_differentiableAt] with z hz
  rw [productChart_jacobian hz]
  by_cases ht : z 0 ∈ Ioc (0:ℝ) 1 <;> simp [slabLift,unitTimeWindow,slabWeight,ht]

end FIFN.Euclidean
