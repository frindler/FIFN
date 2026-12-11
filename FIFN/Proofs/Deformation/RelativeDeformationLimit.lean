module
public import FIFN.Proofs.Deformation.RectifiableSweepLimit
public import FIFN.Proofs.Deformation.AtomicDeformation

/-! # Relative deformation with an integral boundary

These lemmas assemble the smooth homotopy and its limit. The identification
of the endpoint with a chain on the prescribed grid is a separate geometric step.
-/
@[expose] public section
noncomputable section
open scoped Classical BigOperators NNReal ENNReal Topology
open Set Filter MeasureTheory
namespace FIFN.Euclidean

theorem relative_deformation_limit_of_charts {d k} (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop)
    {R P : Functional d (k+1)} (hR : normal R) (hP : normal P)
    (p : ChartFamily d k) (he : p.current = bdry R)
    (b : ContDiffBump (0:E d)) (hs : support R ⊆ Metric.ball 0 b.rIn)
    (hone : ∀ i x, p.weight i x ≠ 0 → b (p.chart i x) = 1)
    (f : ℕ → E d → E d) (hf : ∀ n, ContDiff ℝ (⊤:ℕ∞) (f n))
    (hp : ∀ ω, Tendsto (fun n => pushWithCut _ (hf n) b b.contDiff b.hasCompactSupport R ω) u (𝓝 (P ω)))
    {A B : ℝ≥0∞} (hA : A ≠ ⊤) (hB : B ≠ ⊤)
    (hX : ∀ n, mass (straightHomotopy (hf n) b R (mass_finite hR)) ≤ A)
    (hQ : ∀ n, mass (straightHomotopy (hf n) b (bdry R) (mass_finite (normal_bdry hR))) ≤ B)
    (g : ℕ → E k → E d) (hg : ∀ i, ∃ L, LipschitzWith L (g i))
    (hlim : ∀ i, ∀ᵐ x ∂volume, p.weight i x ≠ 0 →
      Tendsto (fun n => f n (p.chart i x)) atTop (𝓝 (g i x)) ∧
      Tendsto (fun n => frame (f n ∘ p.chart i) x) atTop (𝓝 (frame (g i) x)))
    (r : ℝ≥0) (hr : ∀ n x, ‖f n x-x‖ ≤ r)
    (D : ℕ → E k → ℝ) (hD : ∀ i, Integrable (D i)) (hDs : Summable fun i => ∫ x, D i x)
    (hJ : ∀ n i, ∀ᵐ x ∂volume,
      (max 1 ‖fderiv ℝ (f n) (p.chart i x)‖)^k * paramArea (p.chart i) (p.weight i) x ≤ D i x) :
    ∃ (Q : Functional d (k+1)) (X : Functional d (k+2)),
      R = P+Q+bdry X ∧ integral Q ∧ normal X ∧ mass Q ≤ B ∧ mass X ≤ A ∧
      support Q ⊆ Metric.cthickening r (support (bdry R)) ∧ support X ⊆ Metric.cthickening r (support R) := by
  obtain ⟨Q,X,hdec,hnQ,hnX,mq,mx,sq,sx,hqt,_⟩ := exists_straight_deformation_limit u hR hP b hs
    f hf hp hA hB hX hQ (fun n x _ => hr n x)
  have hm : mass p.current ≠ ⊤ := he ▸ mass_finite (normal_bdry hR)
  obtain ⟨U,H,hU,hH,ut,ht⟩ := p.exists_rectifiable_endpoint_and_sweep hm b hone f hf g hg hlim r
    (fun n i x _ => hr n (p.chart i x)) D hD hDs hJ
  have eH : Q = -H := by
    ext ω
    apply tendsto_nhds_unique (hqt ω)
    have h := (ht ω).mono_left hu
    simpa only [he,LinearMap.neg_apply] using h.neg
  have eU : bdry P = U := by
    ext ω
    apply tendsto_nhds_unique (hp (exterior ω))
    have h := (ut ω).mono_left hu
    apply h.congr'
    apply Eventually.of_forall
    intro n
    dsimp only
    rw [he,←bdry_pushWithCut _ _ _ _ _ R (fun x hx => b.eventuallyEq_one_of_mem_ball (hs hx))]
    rfl
  have eq : bdry Q = bdry R-U := by
    have h := congrArg bdry hdec
    simp only [bdry_add,bdry_bdry,add_zero,eU] at h
    rw [h]; abel
  refine ⟨Q,X,hdec,⟨hnQ,?_,?_⟩,hnX,mq,mx,sq,sx⟩
  · rw [eH]; exact integerRectifiable_neg hH
  · rw [eq,←he,sub_eq_add_neg]; exact integerRectifiable_add p.rectifiable_current (integerRectifiable_neg hU)

/-- For one-dimensional inputs the boundary is atomic. Uniform displacement
alone suffices for the integrality step. -/
theorem relative_deformation_limit_one {ι : Type*} (u : Ultrafilter ι) {d}
    {R P : Functional d 1} (hR : normal R) (hP : normal P) (hi : integral (bdry R))
    (b : ContDiffBump (0:E d)) (hs : support R ⊆ Metric.ball 0 b.rIn)
    (f : ι → E d → E d) (hf : ∀ n, ContDiff ℝ (⊤:ℕ∞) (f n))
    (hp : ∀ ω, Tendsto (fun n => pushWithCut _ (hf n) b b.contDiff b.hasCompactSupport R ω) u (𝓝 (P ω)))
    {A B : ℝ≥0∞} (hA : A ≠ ⊤) (hB : B ≠ ⊤)
    (hX : ∀ n, mass (straightHomotopy (hf n) b R (mass_finite hR)) ≤ A)
    (hQ : ∀ n, mass (straightHomotopy (hf n) b (bdry R) (mass_finite (normal_bdry hR))) ≤ B)
    {r : ℝ} (hr : ∀ n x, ‖f n x-x‖ ≤ r) :
    ∃ (Q : Functional d 1) (X : Functional d 2), R = P+Q+bdry X ∧ integral Q ∧ normal X ∧
      mass Q ≤ B ∧ mass X ≤ A ∧ support Q ⊆ Metric.cthickening r (support (bdry R)) ∧
      support X ⊆ Metric.cthickening r (support R) := by
  obtain ⟨Q,X,hdec,_,hnX,mq,mx,sq,sx,hqt,_⟩ := exists_straight_deformation_limit u hR hP b hs
    f hf hp hA hB hX hQ (fun n x _ => hr n x)
  exact ⟨Q,X,hdec,integral_limit_straight_zeroDegree u hi b ((support_bdry_subset R).trans hs) f hf hr hqt,
    hnX,mq,mx,sq,sx⟩

end FIFN.Euclidean
