module

public import FIFN.Proofs.Slicing.TimeWedge
public import FIFN.Proofs.Slicing.ProductIntegration

/-! # Spatial sections and Jacobians of a graph over the time coordinate -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical RealInnerProductSpace
open MeasureTheory Set Filter
namespace FIFN.Euclidean

def timeGraph {d k} (G : E (k+1) → E d) (z : E (k+1)) : E (d+1) := spaceTime (z 0) (G z)
def graphSection {d k} (G : E (k+1) → E d) (t : ℝ) (y : E k) : E d := G (spaceTime t y)

theorem timeGraph_lipschitz {d k} {G : E (k+1) → E d} {L} (h : LipschitzWith L G) :
    ∃ K, LipschitzWith K (timeGraph G) := by
  let A := (timeCoord k).smulRight (timeVec d)
  refine ⟨‖A‖₊+1*L,?_⟩
  convert! A.lipschitzWith.add ((spaceIncl d).isometry.lipschitzWith.comp h) using 1
  funext z; exact spaceTime_eq _ _

theorem graphSection_lipschitz {d k} {G : E (k+1) → E d} {L} (h : LipschitzWith L G) (t : ℝ) :
    LipschitzWith L (graphSection G t) := by
  have H := (LipschitzWith.const (t • timeVec k)).add (spaceIncl k).isometry.lipschitzWith
  have I : LipschitzWith 1 (spaceTime (d := k) t) := by
    rw [show spaceTime (d := k) t = (fun x => t • timeVec k + spaceIncl k x) from funext (spaceTime_eq t)]
    simpa using H
  change LipschitzWith L (G ∘ spaceTime t)
  simpa using h.comp I

theorem timeGraph_frame {d k} {G : E (k+1) → E d} {z : E (k+1)} (h : DifferentiableAt ℝ G z) :
    frame (timeGraph G) z = Fin.cons (timeVec d + spaceIncl d (frame G z 0))
      (fun j => spaceIncl d (frame (graphSection G (z 0)) (spaceProj k z) j)) := by
  have hd : fderiv ℝ (timeGraph G) z =
      (timeCoord k).smulRight (timeVec d) + (spaceIncl d).toContinuousLinearMap ∘L fderiv ℝ G z :=
    (show HasFDerivAt (timeGraph G) _ z from by
      convert! ((timeCoord k).smulRight (timeVec d)).hasFDerivAt.add
        ((spaceIncl d).toContinuousLinearMap.hasFDerivAt.comp z h.hasFDerivAt) using 1
      funext y; exact spaceTime_eq _ _).fderiv
  have hG : DifferentiableAt ℝ G (spaceTime (z 0) (spaceProj k z)) := (spaceTime_recover z).symm ▸ h
  have hs := (hG.hasFDerivAt.comp (spaceProj k z) (spaceTime_hasFDerivAt (z 0) (spaceProj k z))).fderiv
  simp only [spaceTime_recover] at hs
  funext i
  cases i using Fin.cases with
  | zero => simp [frame,hd,timeCoord]
  | succ i =>
    have hi : spaceIncl k (EuclideanSpace.single i 1) = EuclideanSpace.single i.succ 1 := by
      ext j; cases j using Fin.cases <;> simp [spaceIncl,spaceTime]
    simp only [frame,hd,Fin.cons_succ]
    change (EuclideanSpace.single i.succ (1:ℝ) (0:Fin (k+1))) • timeVec d + _ = _
    rw [PiLp.single_apply,ite_eq_right (Fin.succ_ne_zero i).symm,zero_smul,zero_add]
    change _ = spaceIncl d (fderiv ℝ (G ∘ spaceTime (z 0)) (spaceProj k z) _)
    rw [hs]; change _ = spaceIncl d (fderiv ℝ G z (spaceIncl k _)); rw [hi]; rfl

theorem timeWedge_on_graph {d k} (w : Covector d k) (u : E d) (v : Fin k → E d) :
    timeWedge d k w (Fin.cons (timeVec d + spaceIncl d u) (fun j => spaceIncl d (v j))) = w v := by
  let a := Fin.cons (α := fun _ : Fin (k+1) => E (d+1)) (timeVec d + spaceIncl d u) (fun j => spaceIncl d (v j))
  change ContinuousAlternatingMap.alternatizeUncurryFin ((timeCoord d).smulRight (liftSpatialForm d k w)) a = _
  rw [ContinuousAlternatingMap.alternatizeUncurryFin_apply,Fin.sum_univ_succ]
  have h0 : Fin.removeNth 0 a = fun j => spaceIncl d (v j) := by funext j; simp [a,Fin.removeNth]
  simp only [Fin.val_zero,pow_zero,one_smul,h0]
  have hz (j : Fin k) : ((timeCoord d).smulRight (liftSpatialForm d k w)) (a j.succ) (Fin.removeNth j.succ a) = 0 := by
    change (0:ℝ)*_ = 0
    simp
  simp only [hz,smul_zero,Finset.sum_const_zero,add_zero]
  change (1+0:ℝ)*w v = _; simp

theorem graphSection_area_le {d k} {G : E (k+1) → E d} {z : E (k+1)} (h : DifferentiableAt ℝ G z) :
    jacobian (graphSection G (z 0)) (spaceProj k z) ≤ jacobian (timeGraph G) z := by
  let v := frame (graphSection G (z 0)) (spaceProj k z)
  let b (j : Fin k) := spaceIncl d (v j)
  let u := frame G z 0
  let W := exteriorPower.ιMulti ℝ (k+1) (M := E (d+1))
  have horth : inner ℝ (W (Fin.cons (timeVec d) b)) (W (Fin.cons (spaceIncl d u) b)) = 0 := by
    rw [exteriorPower.inner_ιMulti_ιMulti]
    apply Matrix.det_eq_zero_of_column_eq_zero 0
    intro j
    cases j using Fin.cases <;> exact time_inner_space _
  have hnorm : ‖W (Fin.cons (timeVec d) b)‖ = jacobian (graphSection G (z 0)) (spaceProj k z) := by
    let f := graphSection G (z 0)
    have hf : DifferentiableAt ℝ f (spaceProj k z) := by
      apply DifferentiableAt.comp _ _ (spaceTime_hasFDerivAt _ _).differentiableAt
      rwa [spaceTime_recover]
    rw [←productChart_jacobian (z := z) hf,←wedgeNorm_eq_jacobian,productChart_frame hf]
  rw [←wedgeNorm_eq_jacobian (timeGraph G),timeGraph_frame h,←hnorm]
  change _ ≤ ‖W (Fin.cons (timeVec d + spaceIncl d u) b)‖
  rw [show W (Fin.cons (timeVec d + spaceIncl d u) b) = W (Fin.cons (timeVec d) b) + W (Fin.cons (spaceIncl d u) b) from W.map_vecCons_add ..]
  nlinarith [norm_add_sq_real (W (Fin.cons (timeVec d) b)) (W (Fin.cons (spaceIncl d u) b)),
    horth,sq_nonneg ‖W (Fin.cons (spaceIncl d u) b)‖,norm_nonneg (W (Fin.cons (timeVec d) b) + W (Fin.cons (spaceIncl d u) b))]

end FIFN.Euclidean
