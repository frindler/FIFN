module

public import FIFN.Proofs.Deformation.CellularAssembly

/-! # Coordinate projection and inclusion for a single open face -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical NNReal Topology
open Set Filter Metric
namespace FIFN.Euclidean

def intrinsicCube {d p} (Q : Cube d p) : Cube p p :=
  ⟨fun i => Q.base (Q.dir i),(OrderIso.refl _).toOrderEmbedding⟩

def faceInclusion {d p} (h : ℝ) (Q : Cube d p) (y : E p) : E d :=
  (axisSection Q).replace (gridPoint h Q.base) y

theorem faceInclusion_active {d p} (h : ℝ) (Q : Cube d p) (y : E p) (i : Fin p) :
    faceInclusion h Q y (Q.dir i) = y i := axisSection_replace_active ..

theorem faceInclusion_passive {d p} (h : ℝ) (Q : Cube d p) (y : E p) {i : Fin d} (hi : i ∉ activeAxes Q) :
    faceInclusion h Q y i = h*Q.base i :=
  axisSection_replace_inactive Q _ _ (fun l he => hi (he ▸ Finset.mem_image_of_mem _ (Finset.mem_univ l)))

theorem faceInclusion_smooth {d p} (h : ℝ) (Q : Cube d p) : ContDiff ℝ (⊤:ℕ∞) (faceInclusion h Q) :=
  contDiff_const.add ((axisSection Q).incl.contDiff.comp (contDiff_id.sub contDiff_const))

theorem faceInclusion_chart {d p} (h : ℝ) (Q : Cube d p) (t : Coordinates p) :
    faceInclusion h Q (chart h (intrinsicCube Q) t) = chart h Q t := by
  ext i
  by_cases hi : i ∈ activeAxes Q
  · obtain ⟨j,rfl⟩ := axis_index Q hi
    rw [faceInclusion_active,chart_on_axis]
    exact chart_on_axis h (intrinsicCube Q) t j
  · rw [faceInclusion_passive _ _ _ hi,chart_off_axis _ _ _ _ hi]

theorem incl_intrinsic_frame {d p} (Q : Cube d p) (j : Fin p) :
    (axisSection Q).incl (cubeFrame (intrinsicCube Q) j) = cubeFrame Q j := by
  ext i
  by_cases hi : i ∈ activeAxes Q
  · obtain ⟨l,rfl⟩ := axis_index Q hi
    change insertAxes Q _ _ = _
    rw [insertAxes_active]
    simp [cubeFrame,intrinsicCube]
  · change insertAxes Q _ _ = _
    rw [insertAxes_inactive Q _ (i := i) (fun l he => hi (Finset.mem_image.mpr ⟨l,Finset.mem_univ _,he⟩))]
    have hn : i ≠ Q.dir j := fun he => hi (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,he.symm⟩)
    simp [cubeFrame,hn]

def facePull {d p k} (h : ℝ) (Q : Cube d p) (ω : Test d k) : Test p k := by
  let g := faceInclusion h Q
  let A : Covector d k →L[ℝ] Covector p k := ContinuousAlternatingMap.compContinuousLinearMapCLM (axisSection Q).incl
  refine ⟨fun y => (ω.val (g y)).compContinuousLinearMap (axisSection Q).incl,?_,?_⟩
  · exact A.contDiff.comp (ω.property.1.comp (faceInclusion_smooth h Q))
  · apply HasCompactSupport.of_support_subset_isCompact (ω.property.2.image (axisSection Q).proj.continuous)
    intro y hy
    refine ⟨g y,subset_tsupport _ (fun hz => ?_),(axisSection Q).proj_replace _ _⟩
    apply hy
    change A (ω.val (g y)) = 0
    rw [hz,map_zero]

theorem cubeEval_facePull {d p} (h : ℝ) (Q : Cube d p) (ω : Test d p) :
    cubeEval h (intrinsicCube Q) (facePull h Q ω) = cubeEval h Q ω := by
  rw [cubeEval_coords,cubeEval_coords]
  congr 1
  apply MeasureTheory.setIntegral_congr_fun measurableSet_Icc
  intro t _
  change ω.val (faceInclusion h Q _) (fun i => (axisSection Q).incl (cubeFrame (intrinsicCube Q) i)) = _
  simp_rw [faceInclusion_chart,incl_intrinsic_frame]

theorem faceTube_active_interval {d p} {h : ℝ} {Q : Cube d p} {x : E d}
    (hx : x ∈ faceTube h Q) {i} (hi : i ∈ activeAxes Q) :
    (Q.base i:ℝ) < x i/h ∧ x i/h < Q.base i + 1 := by
  obtain ⟨u,hu⟩ := mem_iUnion.mp hx
  have hb := cellCut_bounds hu i
  exact ⟨by linarith [hb.2.2.mp hi,u.property.1],by linarith [hb.2.1,u.property.1]⟩

theorem faceTube_active_offGrid {d p} {h : ℝ} (hh : 0<h) {Q : Cube d p} {x : E d}
    (hx : x ∈ faceTube h Q) {i} (hi : i ∈ activeAxes Q) : ¬onMesh h (x i) := by
  obtain ⟨a,b⟩ := faceTube_active_interval hx hi
  rintro ⟨z,e⟩
  rw [e,mul_div_cancel_left₀ _ hh.ne'] at a b
  have h₁ : Q.base i < z := by exact_mod_cast a
  have h₂ : z < Q.base i+1 := by exact_mod_cast (show (z:ℝ) < (Q.base i:ℝ)+1 from b)
  omega

theorem faceTube_passive_grid {d p} {h : ℝ} (hh : 0<h) {Q : Cube d p} {x : E d}
    (hx : x ∈ faceTube h Q) {i} (_hi : i ∉ activeAxes Q) (hg : onMesh h (x i)) :
    x i = h*Q.base i := by
  obtain ⟨u,hu⟩ := mem_iUnion.mp hx
  obtain ⟨hl,hr,_⟩ := cellCut_bounds hu i
  obtain ⟨z,e⟩ := hg
  rw [e,mul_div_cancel_left₀ _ hh.ne'] at hl hr
  have h₁ : Q.base i-1 < z := by exact_mod_cast (show (Q.base i:ℝ)-1<z by linarith [u.property.2])
  have h₂ : z < Q.base i+1 := by exact_mod_cast (show (z:ℝ)<Q.base i+1 by linarith [u.property.1])
  simpa [show z = Q.base i by omega] using e

theorem active_eq_of_offGrid {d p} (Q : Cube d p) {s : Finset (Fin d)} (hs : s.card ≤ p)
    {h : ℝ} {x : E d} (hg : ∀ i ∉ s, onMesh h (x i)) (hoff : ∀ i ∈ activeAxes Q, ¬onMesh h (x i)) :
    activeAxes Q = s :=
  Finset.eq_of_subset_of_card_le (fun i hi => by_contra fun hn => hoff i hi (hg i hn)) (hs.trans_eq (card_activeAxes Q).symm)

theorem proj_mem_intrinsic_tube {d p} {h : ℝ} {Q : Cube d p} {y : E p}
    (hy : faceInclusion h Q y ∈ faceTube h Q) : y ∈ faceTube h (intrinsicCube Q) := by
  obtain ⟨u,hu⟩ := mem_iUnion.mp hy
  apply mem_iUnion.mpr; refine ⟨u,?_⟩
  change (∏ i, _) ≠ 0
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  have hi : Q.dir i ∈ activeAxes Q := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have H := Finset.prod_ne_zero_iff.mp (show (∏ a, window u (Q.base a) (a ∈ activeAxes Q) (faceInclusion h Q y a/h)) ≠ 0 from hu) (Q.dir i) (Finset.mem_univ _)
  have hi' : i ∈ activeAxes (intrinsicCube Q) := Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  change window u (Q.base (Q.dir i)) (i ∈ activeAxes (intrinsicCube Q)) (y i/h) ≠ 0
  have eqWindow (A B : Prop) [a : Decidable A] [b : Decidable B] (e : A = B) :
      (window u (Q.base (Q.dir i)) A : ℝ → ℝ) = (window u (Q.base (Q.dir i)) B : ℝ → ℝ) := by subst B; cases Subsingleton.elim a b; rfl
  rw [eqWindow _ _ (propext (iff_of_true hi' hi))]
  simpa only [faceInclusion_active] using H

theorem tsupport_facePull {d p k} {h : ℝ} {Q : Cube d p} (ω : Test d k) (hs : tsupport ω.val ⊆ faceTube h Q) :
    tsupport (facePull h Q ω).val ⊆ faceTube h (intrinsicCube Q) := by
  have H : tsupport (facePull h Q ω).val ⊆ faceInclusion h Q ⁻¹' tsupport ω.val := by
    apply closure_minimal _ ((isClosed_tsupport _).preimage (faceInclusion_smooth h Q).continuous)
    intro y hy
    apply subset_tsupport ω.val
    intro he; apply hy
    change (ω.val (faceInclusion h Q y)).compContinuousLinearMap _ = 0
    rw [he]
    ext v; rfl
  exact fun _ hy => proj_mem_intrinsic_tube (hs (H hy))

end FIFN.Euclidean
