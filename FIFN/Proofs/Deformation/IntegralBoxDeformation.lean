module
public import FIFN.Proofs.Deformation.UnitBoxBoundarySweep
public import FIFN.Proofs.Slicing.ProjectedSlice

/-! # Integral currents under one step of the box deformation

For every compactly supported integral current of degree below the ambient
dimension, both the endpoint and its homotopy are integral for almost every
centre. Boundary currents use the same centre as the input.
-/
@[expose] public section
noncomputable section
open scoped Classical NNReal ENNReal Topology
open Set Filter MeasureTheory
namespace FIFN.Euclidean

private theorem compact_box_limits {d k} {T U : Functional d k} {H : Functional d (k+1)} (hn : normal T)
    {a : E d} (ha : ∀ i, |a i| ≤ 1/2) (b : ContDiffBump (0:E d))
    (ht : ∀ ω, Tendsto (fun n => pushWithCut _ (unitBoxStage_smooth a n) b b.contDiff b.hasCompactSupport T ω) atTop (𝓝 (U ω)))
    (hh : ∀ ω, Tendsto (fun n => straightHomotopy (unitBoxStage_smooth a n) b T (mass_finite hn) ω) atTop (𝓝 (H ω))) :
    IsCompact (support U) ∧ IsCompact (support H) := by
  obtain ⟨_,_,hb⟩ := unitBox_deformation_estimates d
  let r := 4*(d:ℝ)
  have hmove n x : ‖unitBoxStage a n x-x‖ ≤ r := (hb a ha (boxScale n) (boxScale_pos n) x).1
  constructor
  · apply (b.hasCompactSupport.cthickening (r := r)).of_isClosed_subset (isClosed_support _)
    apply deformation_support_limit_in_closed ht Metric.isClosed_cthickening
    intro n x hx
    obtain ⟨y,hy,rfl⟩ := deformation_support_push_subset (unitBoxStage_smooth a n) _ _ _ T hx
    exact Metric.mem_cthickening_of_dist_le _ y r _ hy (by rw [dist_eq_norm]; exact hmove n y)
  · apply ((support_compact hn).cthickening (r := r)).of_isClosed_subset (isClosed_support _)
    exact deformation_support_limit_in_closed hh Metric.isClosed_cthickening (fun n =>
      support_straightHomotopy_in_thickening _ b hn fun x _ => hmove n x)

/-- This is the integral-current part of one radial deformation on the standard
box. It applies in every degree strictly below the ambient dimension. -/
theorem ae_unitBox_integral_sweep {d k} (hk : k < d) {T : Functional d k} (hi : integral T)
    (b : ContDiffBump (0:E d)) (hs : support T ⊆ Metric.ball 0 b.rIn) :
    ∀ᵐ a ∂volume.restrict (Metric.ball (0:E d) (1/2)),
    ∃ (U : Functional d k) (H : Functional d (k+1)), integral U ∧ integral H ∧
      (∀ ω, Tendsto (fun n => pushWithCut _ (unitBoxStage_smooth a n) b b.contDiff b.hasCompactSupport T ω) atTop (𝓝 (U ω))) ∧
      (∀ ω, Tendsto (fun n => straightHomotopy (unitBoxStage_smooth a n) b T (mass_finite (normal_of_integral hi)) ω) atTop (𝓝 (H ω))) := by
  have h₁ := ae_unitBox_rectifiable_sweep hk (normal_of_integral hi) (rectifiable_of_integral hi) b hs
  have hhalf : ∀ᵐ a ∂volume.restrict (Metric.ball (0:E d) (1/2)), ∀ i, |a i| ≤ 1/2 := by
    filter_upwards [ae_restrict_mem (μ := volume) Metric.isOpen_ball.measurableSet] with a ha i
    exact (PiLp.norm_apply_le (p := 2) a i).trans (by apply le_of_lt; simpa [Metric.mem_ball] using ha)
  cases k with
  | zero =>
    filter_upwards [h₁,hhalf] with a h ha
    obtain ⟨U,H,ru,rh,ut,ht⟩ := h
    obtain ⟨cU,cH⟩ := compact_box_limits hi.1 ha b ut ht
    have eb : bdry H = U-T := by
      ext ω
      apply tendsto_nhds_unique (ht (exterior ω))
      apply ((ut ω).sub tendsto_const_nhds).congr
      intro n
      exact (DFunLike.congr_fun (bdry_straightHomotopy_zeroDegree (unitBoxStage_smooth a n) b hi.1 hs) ω).symm
    have hu : integral U := ⟨⟨cU,mass_finite_of_rectifiable ru⟩,ru⟩
    have hb : integral (bdry H) := eb ▸ integral_sub hu hi
    refine ⟨U,H,hu,⟨⟨cH,mass_finite_of_rectifiable rh,mass_finite (normal_of_integral hb)⟩,rh,rectifiable_of_integral hb⟩,ut,ht⟩
  | succ k =>
    have h₂ := ae_unitBox_rectifiable_sweep (Nat.lt_trans (Nat.lt_succ_self _) hk)
      (normal_bdry hi.1) hi.2.2 b ((support_bdry_subset T).trans hs)
    filter_upwards [h₁,h₂,hhalf] with a h₁ h₂ ha
    obtain ⟨U,H,ru,rh,ut,ht⟩ := h₁
    obtain ⟨V,J,rv,rj,vt,jt⟩ := h₂
    obtain ⟨cU,cH⟩ := compact_box_limits hi.1 ha b ut ht
    have eu : bdry U = V := by
      ext ω
      apply tendsto_nhds_unique (ut (exterior ω))
      apply (vt ω).congr
      intro n
      exact (DFunLike.congr_fun (bdry_pushWithCut _ (unitBoxStage_smooth a n) b b.contDiff b.hasCompactSupport T
        (fun x hx => b.eventuallyEq_one_of_mem_ball (hs hx))) ω).symm
    have eb : bdry H = U-T-J := by
      ext ω
      apply tendsto_nhds_unique (ht (exterior ω))
      apply (((ut ω).sub tendsto_const_nhds).sub (jt ω)).congr
      intro n
      exact (DFunLike.congr_fun (bdry_straightHomotopy (unitBoxStage_smooth a n) b hi.1 hs) ω).symm
    have rb : integerRectifiable (bdry H) := by
      rw [eb,sub_eq_add_neg,sub_eq_add_neg]
      exact integerRectifiable_add (integerRectifiable_add ru (integerRectifiable_neg (rectifiable_of_integral hi))) (integerRectifiable_neg rj)
    have rub : integerRectifiable (bdry U) := eu ▸ rv
    exact ⟨U,H,⟨⟨cU,mass_finite_of_rectifiable ru,mass_finite_of_rectifiable rub⟩,ru,rub⟩,
      ⟨⟨cH,mass_finite_of_rectifiable rh,mass_finite_of_rectifiable rb⟩,rh,rb⟩,ut,ht⟩

theorem support_cut_push_subset {d j} {T : Functional d j} (hT : IsCompact (support T))
    {f : E d → E d} (hf : ContDiff ℝ (⊤:ℕ∞) f) (b : ContDiffBump (0:E d)) :
    support (pushWithCut f hf b b.contDiff b.hasCompactSupport T) ⊆ f '' support T := by
  intro x hx
  by_contra hn
  apply (notMem_support_iff _ _).mpr ⟨_,(hT.image hf.continuous).isClosed.isOpen_compl,hn,?_⟩ hx
  intro ω hω
  change T (pullTest f hf b b.contDiff b.hasCompactSupport ω) = 0
  rw [←map_zero T]
  apply eval_eq_of_local
  intro z hz
  have hn : f z ∉ tsupport ω.val := fun h => hω h ⟨z,hz,rfl⟩
  filter_upwards [hf.continuous.continuousAt (notMem_tsupport_iff_eventuallyEq.mp hn)] with y hy
  change b y • (ω.val (f y)).compContinuousLinearMap _ = 0
  rw [show ω.val (f y) = 0 from hy]
  ext v
  exact mul_zero _

/-- For a real normal current with integral boundary, the radial stages produce
an integral correction at almost every centre. Uniform stage mass estimates
pass to the three pieces. -/
theorem ae_unitBox_relative_deformation {d k} (hk : k < d) {R : Functional d (k+1)}
    (hR : normal R) (hi : integral (bdry R)) (b : ContDiffBump (0:E d))
    (hs : support R ⊆ Metric.ball 0 b.rIn) :
    ∀ᵐ a ∂volume.restrict (Metric.ball (0:E d) (1/2)),
    ∀ (u : Ultrafilter ℕ), (u : Filter ℕ) ≤ atTop →
    ∀ (M A B : ℝ≥0∞), M ≠ ⊤ → A ≠ ⊤ → B ≠ ⊤ →
    (∀ n, mass (pushWithCut _ (unitBoxStage_smooth a n) b b.contDiff b.hasCompactSupport R) ≤ M) →
    (∀ n, mass (straightHomotopy (unitBoxStage_smooth a n) b R (mass_finite hR)) ≤ A) →
    (∀ n, mass (straightHomotopy (unitBoxStage_smooth a n) b (bdry R) (mass_finite (normal_bdry hR))) ≤ B) →
    ∃ (P Q : Functional d (k+1)) (X : Functional d (k+2)),
      R = P+Q+bdry X ∧ normal P ∧ integral (bdry P) ∧ integral Q ∧ normal X ∧
      mass P ≤ M ∧ mass Q ≤ B ∧ mass X ≤ A ∧
      support Q ⊆ Metric.cthickening (4*(d:ℝ)) (support (bdry R)) ∧
      support X ⊆ Metric.cthickening (4*(d:ℝ)) (support R) ∧
      support P ⊆ Metric.cthickening (4*(d:ℝ)) (support R) ∧
      ∀ N : ℝ≥0∞, (∀ n, mass (pushWithCut _ (unitBoxStage_smooth a n) b b.contDiff b.hasCompactSupport (bdry R)) ≤ N) → mass (bdry P) ≤ N := by
  have h := ae_unitBox_integral_sweep hk hi b ((support_bdry_subset R).trans hs)
  filter_upwards [h,ae_restrict_mem (μ := volume) Metric.isOpen_ball.measurableSet] with a h ha
  intro u hu M A B hM hA hB mp mx mq
  obtain ⟨U,H,hiU,hiH,ut,ht⟩ := h
  obtain ⟨P,pt,mP⟩ := exists_limit_of_bounded_mass u _ hM mp
  have eU : bdry P = U := by
    ext ω
    apply tendsto_nhds_unique (pt (exterior ω))
    apply ((ut ω).mono_left hu).congr'
    apply Eventually.of_forall
    intro n
    exact (DFunLike.congr_fun (bdry_pushWithCut _ (unitBoxStage_smooth a n) b b.contDiff b.hasCompactSupport R
      (fun x hx => b.eventuallyEq_one_of_mem_ball (hs hx))) ω).symm
  obtain ⟨_,_,hb⟩ := unitBox_deformation_estimates d
  have ha' (i) : |a i| ≤ 1/2 :=
    (PiLp.norm_apply_le (p := 2) a i).trans (by apply le_of_lt; simpa [Metric.mem_ball] using ha)
  have move n x : ‖unitBoxStage a n x-x‖ ≤ 4*(d:ℝ) := (hb a ha' (boxScale n) (boxScale_pos n) x).1
  have hP : normal P := by
    refine ⟨?_,(mP.trans_lt hM.lt_top).ne,eU ▸ mass_finite (normal_of_integral hiU)⟩
    apply (b.hasCompactSupport.cthickening (r := 4*(d:ℝ))).of_isClosed_subset (isClosed_support _)
    apply deformation_support_limit_in_closed pt Metric.isClosed_cthickening
    intro n x hx
    obtain ⟨y,hy,rfl⟩ := deformation_support_push_subset (unitBoxStage_smooth a n) _ _ _ R hx
    exact Metric.mem_cthickening_of_dist_le _ y _ _ hy (by rw [dist_eq_norm]; exact move n y)
  obtain ⟨Q,X,he,_,hnX,mQ,mX,sQ,sX,qt,_⟩ := exists_straight_deformation_limit u hR hP b hs
    _ (unitBoxStage_smooth a) pt hA hB mx mq (fun n x _ => move n x)
  have eH : Q = -H := by
    ext ω
    apply tendsto_nhds_unique (qt ω)
    simpa only [LinearMap.neg_apply] using ((ht ω).mono_left hu).neg
  refine ⟨P,Q,X,he,hP,eU ▸ hiU,eH ▸ integral_neg hiH,hnX,mP,mQ,mX,sQ,sX,?_,?_⟩
  · apply deformation_support_limit_in_closed pt Metric.isClosed_cthickening
    intro n x hx
    obtain ⟨y,hy,rfl⟩ := support_cut_push_subset (support_compact hR) (unitBoxStage_smooth a n) b hx
    exact Metric.mem_cthickening_of_dist_le _ y _ _ hy (by rw [dist_eq_norm]; exact move n y)
  · intro N hN
    rw [eU]
    refine iSup_le fun ω => iSup_le fun hω => ?_
    apply le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (ut ω).abs)
    exact Eventually.of_forall fun n => (eval_le_mass _ ω hω).trans (hN n)

end FIFN.Euclidean
