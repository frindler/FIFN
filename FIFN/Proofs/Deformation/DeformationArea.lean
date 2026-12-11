module
public import FIFN.Proofs.Slicing.ProjectedRestriction

/-! # Distortion of parametric area by a bounded derivative -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical TensorProduct NNReal
open Set MeasureTheory
namespace FIFN.Euclidean

/-- Uniform bound for the induced map on exterior powers over a bounded ball of linear maps. -/
theorem bounded_exterior_distortion (a d k : ℕ) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : E a →L[ℝ] E d), ‖L‖ ≤ M → ∀ v : ⋀[ℝ]^k (E a),
      ‖exteriorPower.map k L.toLinearMap v‖ ≤ C*‖v‖ := by
  let b := (EuclideanSpace.basisFun (Fin a) ℝ).toBasis
  let B := b.exteriorPower k
  let coord (s : Set.powersetCard (Fin a) k) := LinearMap.toContinuousLinearMap (B.coord s)
  let J (z : Fin k → E d) := Real.sqrt (Matrix.det (fun i j : Fin k => inner ℝ (z i) (z j)))
  have hJ : Continuous J := by unfold J; fun_prop
  let v (s : Set.powersetCard (Fin a) k) := b ∘ Set.powersetCard.ofFinEmbEquiv.symm s
  have hB s : B s = exteriorPower.ιMulti ℝ k (v s) := exteriorPower.basis_apply ..
  have hnorm (L : E a →L[ℝ] E d) s : ‖exteriorPower.map k L.toLinearMap (B s)‖ =
      J (fun i => L (v s i)) := by
    rw [hB,exteriorPower.map_apply_ιMulti]
    change ‖exteriorPower.ιMulti ℝ k (L.toLinearMap ∘ v s)‖ = Real.sqrt (Matrix.gram ℝ (L.toLinearMap ∘ v s)).det
    rw [←exteriorPower.inner_ιMulti_self,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]
  have hc s : Continuous (fun L : E a →L[ℝ] E d => J (fun i => L (v s i))) :=
    hJ.comp (continuous_pi fun i => (ContinuousLinearMap.apply ℝ (E d) (v s i)).continuous)
  let K := Metric.closedBall (0 : E a →L[ℝ] E d) M
  choose c hc' using fun s => (isCompact_closedBall (0 : E a →L[ℝ] E d) M).exists_bound_of_continuousOn (hc s).continuousOn
  let C := ∑ s, ‖coord s‖ * |c s|
  refine ⟨C,Finset.sum_nonneg (fun s _ => mul_nonneg (coord s).opNorm_nonneg (abs_nonneg _)),?_⟩
  intro L hL w
  have hLK : L ∈ K := by simpa [K,Metric.mem_closedBall] using hL
  calc
    ‖exteriorPower.map k L.toLinearMap w‖ = ‖∑ s, B.repr w s • exteriorPower.map k L.toLinearMap (B s)‖ := by
      conv_lhs => arg 1; arg 2; rw [←B.sum_repr w]
      simp only [map_sum,map_smul]
    _ ≤ ∑ s, ‖B.repr w s • exteriorPower.map k L.toLinearMap (B s)‖ := norm_sum_le ..
    _ ≤ ∑ s, (‖coord s‖ * |c s|) * ‖w‖ := by
      refine Finset.sum_le_sum fun s _ => ?_
      rw [norm_smul,hnorm]
      have hval := hc' s L hLK
      rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)] at hval
      exact (mul_le_mul ((coord s).le_opNorm w) (hval.trans (le_abs_self _)) (Real.sqrt_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring)
    _ = C*‖w‖ := by rw [Finset.sum_mul]

/-- The bound on the unit operator ball gives the degree-`k` power of a
positive bound on `‖L‖` by multilinearity. -/
theorem exterior_distortion_degree (a d k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (L : E a →L[ℝ] E d) (B : ℝ), 0 < B → ‖L‖ ≤ B → ∀ v : Fin k → E a,
      ‖exteriorPower.ιMulti ℝ k (L ∘ v)‖ ≤ C*B^k*‖exteriorPower.ιMulti ℝ k v‖ := by
  obtain ⟨C,hC,h⟩ := bounded_exterior_distortion a d k 1
  refine ⟨C,hC,?_⟩
  intro L B hB hL v
  let A := B⁻¹ • L
  have ha : ‖A‖ ≤ 1 := by
    change ‖B⁻¹ • L‖ ≤ 1
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hB.le)]
    simpa using (inv_mul_le_iff₀ hB).mpr (by simpa using hL)
  have hk := h A ha (exteriorPower.ιMulti ℝ k v)
  rw [exteriorPower.map_apply_ιMulti] at hk
  have hv : L ∘ v = fun i => B • (A (v i)) := by
    funext i; simp [A,smul_smul,hB.ne']
  rw [hv,AlternatingMap.map_smul_univ,norm_smul]
  simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Real.norm_of_nonneg (pow_nonneg hB.le k)]
  exact (mul_le_mul_of_nonneg_left hk (pow_nonneg hB.le k)).trans_eq (by ring)

set_option backward.isDefEq.respectTransparency false in
/-- Inserting the time vector into a simple exterior vector costs one power
of its length. This separates displacement from spatial distortion. -/
theorem exterior_cons_bound (d k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : E d) (v : Fin k → E d),
    ‖exteriorPower.ιMulti ℝ (k+1) (Fin.cons u v)‖ ≤ C*‖u‖*‖exteriorPower.ιMulti ℝ k v‖ := by
  let A := (exteriorPower.ιMulti ℝ (k+1) (M := E d)).curryLeft
  let W := exteriorPower.alternatingMapLinearEquiv.toLinearMap.comp A
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  let c (i : Fin d) := LinearMap.toContinuousLinearMap (b.coord i)
  let V (i : Fin d) := LinearMap.toContinuousLinearMap (W (b i))
  refine ⟨∑ i, ‖c i‖ * ‖V i‖,Finset.sum_nonneg (fun i _ => mul_nonneg (c i).opNorm_nonneg (V i).opNorm_nonneg),?_⟩
  intro u v
  let ξ := exteriorPower.ιMulti ℝ k v
  have he : W u ξ = exteriorPower.ιMulti ℝ (k+1) (Fin.cons u v) :=
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti (A u) v
  rw [←he]
  calc
    ‖W u ξ‖ = ‖∑ i, b.repr u i • (V i ξ)‖ := by
      conv_lhs => rw [← b.sum_repr u]
      simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply]; rfl
    _ ≤ ∑ i, ‖b.repr u i • (V i ξ)‖ := norm_sum_le ..
    _ ≤ ∑ i, (‖c i‖ * ‖V i‖) * ‖u‖ * ‖ξ‖ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul]
      exact (mul_le_mul ((c i).le_opNorm u) ((V i).le_opNorm ξ) (norm_nonneg _)
        (mul_nonneg (c i).opNorm_nonneg (norm_nonneg _))).trans_eq (by ring)
    _ = _ := by rw [Finset.sum_mul,Finset.sum_mul]

/-- A chart may have arbitrary eccentricity. Only the Lipschitz constant of the
outer map enters the factor multiplying its parametric Jacobian. -/
theorem jacobian_comp_bound {a d k} {F : E a → E d} {L : ℝ≥0}
    (hF : LipschitzWith L F) (hD : Differentiable ℝ F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (g : E k → E a) x, DifferentiableAt ℝ g x →
      jacobian (F ∘ g) x ≤ C * jacobian g x := by
  obtain ⟨C,hC,h⟩ := bounded_exterior_distortion a d k L
  refine ⟨C,hC,?_⟩
  intro g x hx
  have he : frame (F ∘ g) x = (fderiv ℝ F (g x)) ∘ frame g x := by
    funext i; rw [frame,fderiv_comp x (hD _) hx]; rfl
  rw [←wedgeNorm_eq_jacobian,←wedgeNorm_eq_jacobian,he]
  have hE := h _ (norm_fderiv_le_of_lipschitz ℝ hF (x₀ := g x)) (exteriorPower.ιMulti ℝ k (frame g x))
  rw [exteriorPower.map_apply_ιMulti] at hE
  exact hE

end FIFN.Euclidean
