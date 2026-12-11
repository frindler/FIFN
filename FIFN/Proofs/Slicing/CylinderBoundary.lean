module

public import FIFN.Proofs.Slicing.TimeDerivative

/-! # The product boundary formula for a current times the unit interval -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal
open Set MeasureTheory ContinuousAlternatingMap
namespace FIFN.Euclidean

theorem spaceTime_hasFDerivAt {d} (t : ℝ) (x : E d) :
    HasFDerivAt (spaceTime t) (spaceIncl d).toContinuousLinearMap x := by
  have H := ((spaceIncl d).toContinuousLinearMap.hasFDerivAt (x := x)).const_add (t • timeVec d)
  convert! H using 1
  funext y; exact spaceTime_eq _ _

theorem fderiv_timeTest {d k j} (A : Covector (d+1) j →L[ℝ] Covector d k)
    (ω : Test (d+1) j) (t : ℝ) (x : E d) :
    fderiv ℝ (timeTest A t ω).val x =
      A ∘L (fderiv ℝ ω.val (spaceTime t x)) ∘L (spaceIncl d).toContinuousLinearMap :=
  (A.hasFDerivAt.comp x (((ω.property.1.differentiable (by simp)).differentiableAt.hasFDerivAt).comp x
    (spaceTime_hasFDerivAt t x))).fderiv

/-- Cartan's identity in the time direction, with the time vector in the first slot. -/
theorem timeTest_exterior {d k} (ω : Test (d+1) (k+1)) (t : ℝ) :
    timeTest (contractedForm d (k+1)) t (exterior ω) =
      timeTest (spatialForm d (k+1)) t (timeDerivative ω) -
        exterior (timeTest (contractedForm d k) t ω) := by
  apply Subtype.ext
  funext x
  ext v
  let D := fderiv ℝ ω.val (spaceTime t x)
  let w := fun i => spaceIncl d (v i)
  change (alternatizeUncurryFin D) (Fin.cons (timeVec d) w) =
    D (timeVec d) w - (alternatizeUncurryFin (fderiv ℝ (timeTest (contractedForm d k) t ω).val x)) v
  rw [fderiv_timeTest,alternatizeUncurryFin_apply,alternatizeUncurryFin_apply,Fin.sum_univ_succ]
  have h0 : Fin.removeNth (α := fun _ : Fin (k+2) => E (d+1)) 0 (Fin.cons (timeVec d) w) = w := by
    funext j; simp [Fin.removeNth]
  simp only [Fin.val_zero,pow_zero,one_smul,Fin.cons_zero,h0,Fin.val_succ,pow_succ,
    mul_neg_one,neg_smul,Fin.cons_succ,Finset.sum_neg_distrib,sub_eq_add_neg]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  change D (w i) ((Fin.cons (timeVec d) w) ∘ i.succ.succAbove) =
    D (w i) (Fin.cons (timeVec d) _)
  rw [Fin.cons_comp_succ_succAbove]; rfl

theorem timeTest_exterior_zero {d} (ω : Test (d+1) 0) (t : ℝ) :
    timeTest (contractedForm d 0) t (exterior ω) =
      timeTest (spatialForm d 0) t (timeDerivative ω) := by
  apply Subtype.ext; funext x; ext v
  let D := fderiv ℝ ω.val (spaceTime t x)
  change (alternatizeUncurryFin D) (Fin.cons (timeVec d) _) = D (timeVec d) _
  rw [alternatizeUncurryFin_apply,Fin.sum_univ_one]
  simp only [Fin.val_zero,pow_zero,one_smul,Fin.cons_zero]
  congr 1

theorem eval_test_sub {d k} (T : Functional d k) (a b : Test d k) : T (a-b) = T a - T b := by
  have eqTests : a-b = a + (-1:ℝ) • b := by
    apply Subtype.ext; funext x; ext v
    change a.val x v - b.val x v = a.val x v + (-1:ℝ)*b.val x v
    ring
  rw [eqTests]
  exact (T.map_add' _ _).trans <| by rw [T.map_smul']; simp [sub_eq_add_neg]

theorem bdry_cylinder {d k} (T : Functional d (k+1)) (hT : normal T) :
    bdry (cylinder T (mass_finite hT)) =
      timeEmbed 1 T - timeEmbed 0 T - cylinder (bdry T) (mass_finite (normal_bdry hT)) := by
  ext ω
  let A := spatialForm d (k+1)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun t _ => hasDerivAt_timeTest_eval T (mass_finite hT) A ω t)
    ((continuous_timeTest_eval T (mass_finite hT) A (timeDerivative ω)).intervalIntegrable ..)
  change (∫ t in (0:ℝ)..1, T (timeTest _ t (exterior ω))) = _
  simp only [timeTest_exterior,eval_test_sub]
  have hi := (continuous_timeTest_eval (bdry T) (mass_finite (normal_bdry hT)) (contractedForm d k) ω).intervalIntegrable (μ := volume) 0 1
  change (∫ t in (0:ℝ)..1, T (timeTest A t (timeDerivative ω)) - bdry T (timeTest (contractedForm d k) t ω)) = _
  rw [intervalIntegral.integral_sub ((continuous_timeTest_eval T (mass_finite hT) A (timeDerivative ω)).intervalIntegrable ..) hi,hFTC]
  rfl

theorem bdry_cylinder_zeroDegree {d} (T : Functional d 0) (hT : mass T ≠ ⊤) :
    bdry (cylinder T hT) = timeEmbed 1 T - timeEmbed 0 T := by
  ext ω
  change (∫ t in (0:ℝ)..1, T (timeTest _ t (exterior ω))) = _
  simp only [timeTest_exterior_zero]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_timeTest_eval T hT (spatialForm d 0) ω t)
    ((continuous_timeTest_eval T hT _ (timeDerivative ω)).intervalIntegrable ..)

theorem bdry_timeEmbed {d k} (t : ℝ) (T : Functional d (k+1)) :
    bdry (timeEmbed t T) = timeEmbed t (bdry T) := by
  ext ω
  apply congrArg T
  apply Subtype.ext; funext x
  change (extDeriv ω.val (spaceTime t x)).compContinuousLinearMap _ = extDeriv _ x
  have H := extDeriv_pullback (ω := ω.val) (f := spaceTime t) (x := x)
    (ω.property.1.differentiable (by simp)).differentiableAt
    (spaceTime_smooth.comp (contDiff_const.prodMk contDiff_id)).contDiffAt (by simp)
  simp only [(spaceTime_hasFDerivAt t _).fderiv] at H
  exact H.symm

end FIFN.Euclidean
