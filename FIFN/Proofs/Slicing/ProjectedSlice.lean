module

public import FIFN.Proofs.Slicing.TruncationMass
public import FIFN.Proofs.Currents.Locality
public import FIFN.Proofs.Slicing.IntegralCylinder

/-! # The projected lower restriction used as an integral flat-norm competitor -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal Topology
open MeasureTheory Filter Set
namespace FIFN.Euclidean

theorem mass_finite_of_rectifiable {d k} {T : Functional d k} (hr : integerRectifiable T) : mass T ≠ ⊤ := by
  obtain ⟨p,rfl⟩ := exists_chartFamily hr
  obtain ⟨D,hD,hb⟩ := exists_frame_area_bound d k
  apply ne_top_of_le_ne_top (ENNReal.ofReal_ne_top : ENNReal.ofReal (D * ∑' i, ∫ x, paramArea (p.chart i) (p.weight i) x) ≠ ⊤)
  apply iSup_le fun ω => iSup_le fun hw => ENNReal.ofReal_le_ofReal ?_
  have hi (i) : (∫ x, |p.integrand ω i x|) ≤ D * ∫ x, paramArea (p.chart i) (p.weight i) x := by
    rw [←integral_const_mul]
    apply integral_mono (p.integrand_integrable ω i).abs ((p.area_integrable i).const_mul D)
    intro x
    have hj := (hb (ω.val (p.chart i x)) (p.chart i) x).trans
      (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hD (hw _)) (Real.sqrt_nonneg _))
    change |(p.weight i x : ℝ) * _| ≤ _
    change |(p.weight i x : ℝ) * _| ≤ D * (|(p.weight i x : ℝ)| * jacobian _ x)
    rw [abs_mul,mul_left_comm]
    exact mul_le_mul_of_nonneg_left hj (abs_nonneg _)
  change ‖∑' i, ∫ x, p.integrand ω i x‖ ≤ _
  rw [←tsum_mul_left]
  have H := p.integrand_norm_summable ω
  have hs := H.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => norm_integral_le_integral_norm (p.integrand ω i))
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum
    (fun i => (norm_integral_le_integral_norm _).trans (hi i)) (p.area_summable.mul_left D))

theorem lowerTimeTest_tsupport {d k} (t : ℝ) (n : ℕ) (ω : Test d k) :
    tsupport (lowerTimeTest t n ω).val ⊆ spaceProj d ⁻¹' tsupport ω.val := by
  apply closure_minimal _ ((isClosed_tsupport _).preimage (spaceProj d).continuous)
  intro z hz
  apply subset_tsupport
  change ω.val (spaceProj d z) ≠ 0
  intro h
  apply hz
  change _ • liftSpatialForm d k (ω.val (spaceProj d z)) = 0
  rw [h,map_zero,smul_zero]

theorem ChartFamily.support_projectBelow_subset {d k} (p : ChartFamily (d+1) k)
    (hc : IsCompact (support p.current)) (t : ℝ) :
    support (p.projectBelow t).current ⊆ spaceProj d '' support p.current := by
  intro x hx
  by_contra h
  let V := (spaceProj d '' support p.current)ᶜ
  have hv : IsOpen V := (hc.image (spaceProj d).continuous).isClosed.isOpen_compl
  apply ((notMem_support_iff _ _).mpr ⟨V,hv,h,?_⟩) hx
  intro ω hω
  have hz (n) : p.current (lowerTimeTest t n ω) = 0 := by
    apply eval_zero_off_support
    apply Set.disjoint_left.mpr
    intro z hz hS
    exact hω (lowerTimeTest_tsupport t n ω hz) ⟨z,hS,rfl⟩
  exact tendsto_nhds_unique (p.lowerTimeTest_limit ω t) (by simpa only [hz] using (tendsto_const_nhds (x := (0:ℝ)) : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0)))

/-- Spatial projection of the restriction to times strictly below t. The limit
on smooth forms makes the construction independent of the parametrization. -/
def projectedBelow {d k} (S : Functional (d+1) k) (hr : integerRectifiable S) (t : ℝ) : Functional d k :=
  (((exists_chartFamily hr).choose).projectBelow t).current

theorem projectedBelow_rectifiable {d k} (S : Functional (d+1) k) (hr : integerRectifiable S) (t : ℝ) :
    integerRectifiable (projectedBelow S hr t) := ChartFamily.rectifiable_current _

theorem projectedBelow_mass_le {d k} (S : Functional (d+1) k) (hr : integerRectifiable S) (t : ℝ) :
    mass (projectedBelow S hr t) ≤ mass S :=
  ((exists_chartFamily hr).choose.mass_projectBelow_le t).trans_eq (congrArg mass (exists_chartFamily hr).choose_spec)

theorem projectedBelow_support_compact {d k} (S : Functional (d+1) k) (hS : integral S) (t : ℝ) :
    IsCompact (support (projectedBelow S (rectifiable_of_integral hS) t)) := by
  let p := (exists_chartFamily (rectifiable_of_integral hS)).choose
  have he : p.current=S := (exists_chartFamily (rectifiable_of_integral hS)).choose_spec
  have hc := support_compact (normal_of_integral hS)
  rw [← he] at hc
  exact (hc.image (spaceProj d).continuous).of_isClosed_subset (isClosed_support _) (p.support_projectBelow_subset hc t)

/-- The sign comes from the lower endpoint in the boundary of the oriented cylinder. -/
def sliceCompetitor {d k} (S : Functional (d+1) (k+1)) (hS : integral S) (t : ℝ) : Functional d (k+1) :=
  -projectedBelow S (rectifiable_of_integral hS) t

theorem sliceCompetitor_mass {d k} {S : Functional (d+1) (k+1)} (hS : integral S) (t : ℝ) :
    mass (sliceCompetitor S hS t) ≤ mass S := by
  rw [sliceCompetitor,mass_neg]; exact projectedBelow_mass_le ..

theorem sliceCompetitor_integral_of_defect {d k} {T : Functional d k} (hT : integral T)
    {S : Functional (d+1) (k+1)} (hS : integral S) (t : ℝ)
    (hdef : integerRectifiable (T-bdry (sliceCompetitor S hS t))) : integral (sliceCompetitor S hS t) := by
  let Q := sliceCompetitor S hS t
  have hQR : integerRectifiable Q := integerRectifiable_neg (projectedBelow_rectifiable ..)
  have hb : integerRectifiable (bdry Q) := by
    have h := integerRectifiable_add (rectifiable_of_integral hT) (integerRectifiable_neg hdef)
    convert! h using 1
    unfold Q; abel
  have hc : IsCompact (support Q) := by
    rw [show support Q = support (projectedBelow S (rectifiable_of_integral hS) t) from support_neg _]
    exact projectedBelow_support_compact S hS t
  exact ⟨⟨hc,mass_finite_of_rectifiable hQR,mass_finite_of_rectifiable hb⟩,hQR,hb⟩

end FIFN.Euclidean
