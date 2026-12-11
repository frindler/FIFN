module

public import FIFN.Proofs.Deformation.MeshSkeleton
public import FIFN.Proofs.Currents.TopDegree

/-! # Dimension of normal currents carried by a mesh skeleton

The map with coordinates (t-\sin(a t)/a) converges uniformly to the
identity as the mesh frequency tends to infinity. Its differential
annihilates all lattice coordinates, with a uniform Lipschitz bound.
-/
@[expose] public section
noncomputable section
open scoped NNReal ENNReal Classical Topology BigOperators
open Set Filter MeasureTheory Metric
namespace FIFN.Euclidean

private def meshFrequency (h : ℝ) (n : ℕ) := 2*Real.pi*((n:ℝ)+1)/h

private def latticeFlatten {d} (a : ℝ) (x : E d) : E d :=
  WithLp.toLp 2 fun i => x i - Real.sin (a*x i)/a

private theorem latticeFlatten_smooth {d} (a : ℝ) : ContDiff ℝ (⊤:ℕ∞) (latticeFlatten (d := d) a) := by
  apply (contDiff_piLp 2).2
  intro i
  change ContDiff ℝ _ (fun x : E d => x i - Real.sin (a*x i)/a)
  fun_prop

private theorem latticeFlatten_deriv {d} {a : ℝ} (ha : a ≠ 0) (x v : E d) (i : Fin d) :
    fderiv ℝ (latticeFlatten a) x v i = (1 - Real.cos (a*x i))*v i := by
  let L := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) i
  have hcomp := L.hasFDerivAt.comp x (((latticeFlatten_smooth a).differentiable (by simp) x).hasFDerivAt)
  have h := L.hasFDerivAt.sub (((L.hasFDerivAt.const_smul a).sin).const_smul a⁻¹) (x := x)
  have he : (fun y : E d => L y - a⁻¹ • Real.sin (a • L y)) = L ∘ latticeFlatten a := by
    funext y; change y i - a⁻¹ * Real.sin (a*y i) = y i - Real.sin (a*y i)/a
    ring
  change HasFDerivAt (fun y : E d => L y - a⁻¹ • Real.sin (a • L y)) _ x at h
  rw [he] at h
  have e := DFunLike.congr_fun (hcomp.unique h) v
  change fderiv ℝ (latticeFlatten a) x v i = v i - a⁻¹ * (Real.cos (a*x i) * (a*v i)) at e
  rw [e]; field_simp

private theorem latticeFlatten_lattice_deriv {d} {h : ℝ} (hh : 0<h) (n : ℕ) (x v : E d)
    {i : Fin d} (hi : onMesh h (x i)) : fderiv ℝ (latticeFlatten (meshFrequency h n)) x v i = 0 := by
  obtain ⟨z,hz⟩ := hi
  have ha : 0 < meshFrequency h n := by unfold meshFrequency; positivity
  rw [latticeFlatten_deriv ha.ne',hz]
  have e : meshFrequency h n * (h*z) = (↑(((n:ℤ)+1)*z):ℝ)*(2*Real.pi) := by
    unfold meshFrequency; push_cast; field_simp
  rw [e,Real.cos_int_mul_two_pi,sub_self,zero_mul]

private theorem euclidean_norm_le_coord_sum {d} (v : E d) : ‖v‖ ≤ ∑ i, |v i| := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  calc
    ‖v‖ = ‖∑ i, b.repr v i • b i‖ := by rw [b.sum_repr]
    _ ≤ ∑ i, ‖b.repr v i • b i‖ := norm_sum_le ..
    _ = _ := by apply Finset.sum_congr rfl; intro i _; simp [norm_smul,b,Real.norm_eq_abs]

private theorem latticeFlatten_move {d} {a : ℝ} (ha : 0<a) (x : E d) :
    ‖latticeFlatten a x-x‖ ≤ d/a := by
  apply (euclidean_norm_le_coord_sum _).trans
  calc
    _ ≤ ∑ _ : Fin d, (1:ℝ)/a := by
      apply Finset.sum_le_sum; intro i _
      change |x i - Real.sin (a*x i)/a - x i| ≤ _
      rw [sub_sub_cancel_left,abs_neg,abs_div,abs_of_pos ha]
      exact div_le_div_of_nonneg_right (abs_le.mpr ⟨Real.neg_one_le_sin _,Real.sin_le_one _⟩) ha.le
    _ = _ := by simp [div_eq_mul_inv]

private theorem latticeFlatten_norm {d} {a : ℝ} (ha : 0<a) (x : E d) :
    ‖fderiv ℝ (latticeFlatten a) x‖ ≤ 2*d := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply (euclidean_norm_le_coord_sum _).trans
  calc
    _ ≤ ∑ _ : Fin d, (2:ℝ)*‖v‖ := by
      apply Finset.sum_le_sum; intro i _
      rw [latticeFlatten_deriv ha.ne',abs_mul,abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
      exact mul_le_mul (by linarith [Real.neg_one_le_cos (a*x i)]) (PiLp.norm_apply_le (p := 2) v i) (abs_nonneg _) (by norm_num)
    _ = _ := by simp; ring

private theorem latticeFlatten_pull_zero {d k j} {h : ℝ} (hh : 0<h) (n : ℕ) (hj : j<k)
    {x : E d} (hx : x ∈ meshSkeleton h j) (w : Covector d k) :
    w.compContinuousLinearMap (fderiv ℝ (latticeFlatten (meshFrequency h n)) x) = 0 := by
  let s := Finset.univ.filter fun i : Fin d => ¬onMesh h (x i)
  let Q : Cube d s.card := ⟨fun _ => 0,s.orderEmbOfFin rfl⟩
  let S := axisSection Q
  let D := fderiv ℝ (latticeFlatten (meshFrequency h n)) x
  have e (v : E d) : D v = S.incl (S.proj (D v)) := by
    ext i
    by_cases hi : i ∈ s
    · obtain ⟨l,_,hl⟩ := Finset.mem_image.mp (show i ∈ Finset.univ.image Q.dir by
        change i ∈ Finset.univ.image (s.orderEmbOfFin rfl)
        rwa [Finset.image_orderEmbOfFin_univ])
      subst i
      exact (insertAxes_active Q (S.proj (D v)) l).symm
    · have hgrid : onMesh h (x i) := by simpa [s] using hi
      change D v i = insertAxes Q _ i
      rw [insertAxes_inactive Q _ (by
        intro l he
        apply hi
        rw [←he]
        exact s.orderEmbOfFin_mem rfl l)]
      exact latticeFlatten_lattice_deriv hh n x v hgrid
  have hz := covector_eq_zero_of_dimension_lt (lt_of_le_of_lt (show s.card ≤ j from hx) hj) (w.compContinuousLinearMap S.incl)
  ext v
  change w (fun i => D (v i)) = 0
  rw [show (fun i => D (v i)) = (fun i => S.incl (S.proj (D (v i)))) from funext fun i => e (v i)]
  exact DFunLike.congr_fun hz (fun i => S.proj (D (v i)))

private theorem latticeFlatten_sweep_tendsto {d k} {h : ℝ} (hh : 0<h) (b : ContDiffBump (0:E d))
    (T : Functional d k) (hm : mass T ≠ ⊤) (ω : Test d (k+1)) :
    Tendsto (fun n => straightHomotopy (latticeFlatten_smooth (meshFrequency h n)) b T hm ω) atTop (𝓝 0) := by
  obtain ⟨L,hL⟩ := ω.property.2.exists_bound_of_continuous ω.property.1.continuous
  have hL₀ := (norm_nonneg _).trans (hL 0)
  let C := (mass T).toReal*L*(max 1 (2*(d:ℝ)))^k
  have hbound (n : ℕ) : ‖straightHomotopy (latticeFlatten_smooth (meshFrequency h n)) b T hm ω‖ ≤
      C*(d/meshFrequency h n) := by
    let a := meshFrequency h n
    have ha : 0<a := by dsimp [a,meshFrequency]; positivity
    let Ω := pullTest _ (deformationPath_smooth (latticeFlatten_smooth a)) (radialCut b) (radialCut_smooth b) (radialCut_compact b) ω
    change ‖∫ t in (0:ℝ)..1, T (timeTest (contractedForm d k) t Ω)‖ ≤ _
    have est (t : ℝ) (ht : t ∈ uIoc (0:ℝ) 1) :
        ‖T (timeTest (contractedForm d k) t Ω)‖ ≤ C*(d/a) := by
      rw [Real.norm_eq_abs]
      apply (abs_eval_le hm _ (show 0 ≤ (L*(d/a))*(max 1 (2*(d:ℝ)))^k by positivity) ?_).trans_eq
      · dsimp [C]; ring
      · intro x
        apply (straight_contraction_norm (latticeFlatten_smooth a) b (by simpa using uIoc_subset_uIcc ht) x ω).trans
        gcongr
        · exact hL _
        · exact latticeFlatten_move ha x
        · exact latticeFlatten_norm ha x
    simpa using intervalIntegral.norm_integral_le_of_norm_le_const est
  have hz : Tendsto (fun n : ℕ => C*(d/meshFrequency h n)) atTop (𝓝 0) := by
    have e (n : ℕ) : C*(d/meshFrequency h n) = (C*d*h/(2*Real.pi))*(1/((n:ℝ)+1)) := by
      unfold meshFrequency
      have hn : (n:ℝ)+1 ≠ 0 := by positivity
      field_simp [hh.ne',Real.pi_ne_zero,hn]
    simp_rw [e]
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (C*d*h/(2*Real.pi))
  exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) hbound hz)

private theorem eval_zero_of_flatten_pull {d k} {h : ℝ} (hh : 0<h) (T : Functional d (k+1))
    (hn : normal T) (ω : Test d (k+1)) (hw : ∀ n x, x ∈ support T →
      (ω.val (latticeFlatten (meshFrequency h n) x)).compContinuousLinearMap
        (fderiv ℝ (latticeFlatten (meshFrequency h n)) x) = 0) : T ω = 0 := by
  obtain ⟨r,hr⟩ := (support_compact hn).isBounded.subset_ball (0:E d)
  let b : ContDiffBump (0:E d) := ⟨|r|+1,|r|+2,by positivity,by linarith⟩
  have hb : support T ⊆ ball 0 b.rIn := hr.trans (ball_subset_ball (by change r ≤ |r|+1; linarith [le_abs_self r]))
  obtain ⟨m⟩ := exists_massRepresentation T hn
  have hp (n : ℕ) : pushWithCut _ (latticeFlatten_smooth (meshFrequency h n)) b b.contDiff b.hasCompactSupport T ω = 0 := by
    let η := pullTest _ (latticeFlatten_smooth (meshFrequency h n)) b b.contDiff b.hasCompactSupport ω
    have hz : ∫ x, ‖η.val x‖ ∂m.μ = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [m.ae_mem_support] with x hx
      change ‖b x • (ω.val _).compContinuousLinearMap _‖ = 0
      rw [hw n x hx,smul_zero,norm_zero]
    have hB := m.restrict_eval_bound univ MeasurableSet.univ η
    rw [m.restrict_univ,Measure.restrict_univ,hz] at hB
    exact abs_eq_zero.mp (le_antisymm hB (abs_nonneg _))
  have H := (latticeFlatten_sweep_tendsto hh b T (mass_finite hn) (exterior ω)).add
    (latticeFlatten_sweep_tendsto hh b (bdry T) (mass_finite (normal_bdry hn)) ω)
  have he (n : ℕ) := DFunLike.congr_fun (bdry_straightHomotopy (latticeFlatten_smooth (meshFrequency h n)) b hn hb) ω
  have ht : Tendsto (fun _ : ℕ => -T ω) atTop (𝓝 (0:ℝ)) := by
    apply (show Tendsto _ _ (𝓝 (0:ℝ)) from by simpa only [add_zero] using H).congr
    intro n
    specialize he n
    simp only [LinearMap.sub_apply] at he
    rw [hp n] at he
    change straightHomotopy (latticeFlatten_smooth (meshFrequency h n)) b T (mass_finite hn) (exterior ω) =
      (0:ℝ)-T ω-straightHomotopy (latticeFlatten_smooth (meshFrequency h n)) b (bdry T) (mass_finite (normal_bdry hn)) ω at he
    rw [he]; ring
  have := tendsto_nhds_unique tendsto_const_nhds ht
  simpa using this

/-- A compact normal current of degree strictly exceeding the dimension of its
supporting grid skeleton vanishes, for arbitrary real coefficients. -/
theorem eq_zero_of_support_meshSkeleton {d k j} {h : ℝ} (hh : 0<h) (hj : j<k)
    (T : Functional d k) (hn : normal T) (hs : support T ⊆ meshSkeleton h j) : T = 0 := by
  cases k with
  | zero => omega
  | succ k =>
    ext ω
    exact eval_zero_of_flatten_pull hh T hn ω fun n x hx => latticeFlatten_pull_zero hh n hj (hs hx) _

private theorem latticeFlatten_onMesh {d} {h : ℝ} (hh : 0<h) (n : ℕ) (x : E d)
    {i : Fin d} (hi : onMesh h (x i)) : latticeFlatten (meshFrequency h n) x i = x i := by
  obtain ⟨z,hz⟩ := hi
  change x i-Real.sin (meshFrequency h n*x i)/_ = x i
  rw [hz]
  have e : meshFrequency h n * (h*z) = (↑(((n:ℤ)+1)*z):ℝ)*(2*Real.pi) := by
    unfold meshFrequency; push_cast; field_simp
  have hz' (m : ℤ) : Real.sin ((m:ℝ)*(2*Real.pi))=0 := by simpa using Real.sin_int_mul_two_pi_sub 0 m
  rw [e,hz',zero_div,sub_zero]

/-- A normal current supported on the skeleton sees only the restriction of its
tests to the tangent spaces of the affine coordinate planes of that skeleton. -/
theorem eval_zero_of_tangent_vanishing {d k j} {h : ℝ} (hh : 0<h)
    (T : Functional d (k+1)) (hn : normal T) (hs : support T ⊆ meshSkeleton h j)
    (ω : Test d (k+1)) (hw : ∀ s : Finset (Fin d), s.card ≤ j →
      ∀ x : E d, (∀ i ∉ s, onMesh h (x i)) → ∀ v : Fin (k+1) → E d,
      (∀ i ∉ s, ∀ l, v l i = 0) → ω.val x v = 0) : T ω = 0 := by
  apply eval_zero_of_flatten_pull hh T hn ω
  intro n x hx
  let s := Finset.univ.filter fun i : Fin d => ¬onMesh h (x i)
  have hg (i : Fin d) (hi : i ∉ s) : onMesh h (x i) := by simpa [s] using hi
  ext v
  apply hw s (hs hx)
  · intro i hi
    rw [latticeFlatten_onMesh hh n x (hg i hi)]
    exact hg i hi
  · intro i hi l
    exact latticeFlatten_lattice_deriv hh n x (v l) (hg i hi)

end FIFN.Euclidean
