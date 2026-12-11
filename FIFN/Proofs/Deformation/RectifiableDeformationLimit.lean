module
public import FIFN.Proofs.Deformation.StraightHomotopy
public import FIFN.Proofs.Slicing.TruncationMass

/-! # Integer multiplicities under convergence of deformation charts

The limit is constructed from the original integer weights and Lipschitz
parametrizations. A summable area bound controls both integrations, over the
parameter domain and over the countable family of charts.
-/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal Topology
open Set Filter MeasureTheory
namespace FIFN.Euclidean
namespace ChartFamily

private theorem paramArea_nonnegative {d k} (f : E k → E d) (θ : E k → ℤ) (x) :
    0 ≤ paramArea f θ x := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)

private theorem test_area_bound {d k} (ω : Test d k) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (g : E k → E d) (θ : E k → ℤ) x,
      |(θ x : ℝ) * ω.val (g x) (frame g x)| ≤ C * paramArea g θ x := by
  obtain ⟨D,hD,h⟩ := exists_frame_area_bound d k
  obtain ⟨B,hB⟩ := ω.property.2.exists_bound_of_continuous ω.property.1.continuous
  refine ⟨D*B,mul_nonneg hD ((norm_nonneg _).trans (hB 0)),?_⟩
  intro g θ x
  rw [abs_mul,paramArea]
  have he := (h (ω.val (g x)) g x).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hB _) hD) (Real.sqrt_nonneg _))
  simpa only [mul_left_comm,mul_assoc] using mul_le_mul_of_nonneg_left he (abs_nonneg (θ x : ℝ))

private theorem frame_comp_smooth {a d k} {F : E a → E d} (hF : ContDiff ℝ (⊤:ℕ∞) F)
    {c : E k → E a} {x : E k} (hc : DifferentiableAt ℝ c x) :
    frame (F ∘ c) x = fun j => fderiv ℝ F (c x) (frame c x j) := by
  funext j
  rw [frame,fderiv_comp x (hF.differentiable (by simp) _ ) hc]
  rfl

/-- If the charts and their tangent frames converge almost everywhere where the
integer weight is nonzero, and the deformed chart areas have a common summable
integrable majorant, the weak limit of the pushforwards is integer rectifiable. -/
theorem exists_rectifiable_push_limit {a d k} (p : ChartFamily a k)
    (F : ℕ → E a → E d) (hF : ∀ n, ContDiff ℝ (⊤:ℕ∞) (F n))
    (χ : E a → ℝ) (hχ : ContDiff ℝ (⊤:ℕ∞) χ) (hc : HasCompactSupport χ)
    (hone : ∀ i, ∀ᵐ x ∂volume, p.weight i x ≠ 0 → χ (p.chart i x) = 1)
    (g : ℕ → E k → E d) (hg : ∀ i, ∃ L, LipschitzWith L (g i))
    (hlim : ∀ i, ∀ᵐ x ∂volume, p.weight i x ≠ 0 →
      Tendsto (fun n => F n (p.chart i x)) atTop (𝓝 (g i x)) ∧
      Tendsto (fun n => frame (F n ∘ p.chart i) x) atTop (𝓝 (frame (g i) x)))
    (D : ℕ → E k → ℝ) (hD : ∀ i, Integrable (D i))
    (hDs : Summable fun i => ∫ x, D i x)
    (hbound : ∀ n i, ∀ᵐ x ∂volume, paramArea (F n ∘ p.chart i) (p.weight i) x ≤ D i x) :
    ∃ S : Functional d k, integerRectifiable S ∧ ∀ ω,
      Tendsto (fun n => pushWithCut (F n) (hF n) χ hχ hc p.current ω) atTop (𝓝 (S ω)) := by
  let J (v : Fin k → E d) := Real.sqrt (Matrix.det (fun i j : Fin k => inner ℝ (v i) (v j)))
  have hJ : Continuous J := by unfold J; fun_prop
  have harea i : ∀ᵐ x ∂volume, paramArea (g i) (p.weight i) x ≤ D i x := by
    filter_upwards [hlim i,ae_all_iff.mpr (fun n => hbound n i)] with x hx hB
    by_cases hw : p.weight i x = 0
    · simpa [paramArea,hw] using hB 0
    · exact le_of_tendsto (((hJ.tendsto _).comp (hx hw).2).const_mul |(p.weight i x : ℝ)|)
        (Eventually.of_forall hB)
  have hi i : Integrable (paramArea (g i) (p.weight i)) := by
    apply (hD i).mono' ((p.weight_integrable i).1.norm.mul (measurable_jacobian _).aestronglyMeasurable)
    filter_upwards [harea i] with x hx
    change ‖paramArea (g i) (p.weight i) x‖ ≤ _
    rwa [Real.norm_of_nonneg (paramArea_nonnegative ..)]
  let q : ChartFamily d k := {
    chart := g, weight := p.weight, lipschitz := hg, weight_integrable := p.weight_integrable
    area_integrable := hi
    area_summable := Summable.of_nonneg_of_le (fun i => integral_nonneg (fun x => paramArea_nonnegative ..))
      (fun i => integral_mono_ae (hi i) (hD i) (harea i)) hDs }
  refine ⟨q.current,q.rectifiable_current,?_⟩
  intro ω
  obtain ⟨C,hC,hω⟩ := test_area_bound ω
  let v (n i : ℕ) := p.integrand (pullTest _ (hF n) χ hχ hc ω) i
  have hv (n i) : ∀ᵐ x ∂volume, v n i x =
      (p.weight i x : ℝ) * ω.val (F n (p.chart i x)) (frame (F n ∘ p.chart i) x) := by
    filter_upwards [(p.lipschitz i).choose_spec.ae_differentiableAt,hone i] with x hx h1
    by_cases hw : p.weight i x = 0
    · simp [v,integrand,hw]
    · change _ * (χ (p.chart i x) * _) = _
      rw [h1 hw,one_mul,frame_comp_smooth (hF n) hx]
      rfl
  have hdom (n i) : ∀ᵐ x ∂volume, ‖v n i x‖ ≤ C*D i x := by
    filter_upwards [hv n i,hbound n i] with x hx hb
    rw [hx,Real.norm_eq_abs]
    exact (hω (F n ∘ p.chart i) _ _).trans (mul_le_mul_of_nonneg_left hb hC)
  have hval i : Tendsto (fun n => ∫ x, v n i x) atTop (𝓝 (∫ x, q.integrand ω i x)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => C*D i x)
      (fun n => (p.integrand_integrable _ _).1) ((hD i).const_mul _) (fun n => hdom n i)
    filter_upwards [ae_all_iff.mpr (fun n => hv n i),hlim i] with x hx hL
    change Tendsto (fun n => v n i x) atTop (𝓝 (q.integrand ω i x))
    simp_rw [hx]
    by_cases hw : p.weight i x = 0
    · simp [q,integrand,hw]
    · have h := (covector_eval_continuous.tendsto _).comp
        (((ω.property.1.continuous.tendsto _).comp (hL hw).1).prodMk_nhds (hL hw).2)
      exact h.const_mul _
  apply tendsto_tsum_of_dominated_convergence (hDs.mul_left C) hval
  apply Eventually.of_forall
  intro n i
  calc
    ‖∫ x, v n i x‖ ≤ ∫ x, ‖v n i x‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, C*D i x := integral_mono_ae (p.integrand_integrable _ _).norm ((hD i).const_mul _) (hdom n i)
    _ = _ := integral_const_mul _ _

end ChartFamily
end FIFN.Euclidean
