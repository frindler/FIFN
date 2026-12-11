module
public import FIFN.Proofs.Deformation.FaceCutoff
public import FIFN.Proofs.Deformation.LocalizedProjection

/-! # A skeletal current on the interior of an oriented mesh face -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical NNReal ENNReal Topology
open Set Filter Metric
namespace FIFN.Euclidean

theorem faceInclusion_proj_onSheet {d p} {h : ℝ} {Q : Cube d p} {x : E d} (hs : onSheet h Q x) :
    faceInclusion h Q ((axisSection Q).proj x) = x := by
  ext i
  by_cases hi : i ∈ activeAxes Q
  · obtain ⟨j,rfl⟩ := axis_index Q hi
    rw [faceInclusion_active,axisSection_proj]
  · rw [faceInclusion_passive _ _ _ hi,hs i hi]

theorem faceVector_proj {d p} (Q : Cube d p) (v : E d) (hv : ∀ i ∉ activeAxes Q, v i = 0) :
    (axisSection Q).incl ((axisSection Q).proj v) = v := by
  ext i
  change insertAxes Q _ i = v i
  by_cases hi : i ∈ activeAxes Q
  · obtain ⟨j,rfl⟩ := axis_index Q hi
    rw [insertAxes_active,axisSection_proj]
  · rw [insertAxes_inactive Q _ (i := i) (fun j e => hi (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,e⟩)),hv i hi]

theorem face_tangent_eval {d k} {h : ℝ} (hh : 0<h) (Q : Cube d (k+1))
    (ω : Test d (k+1)) (hω : tsupport ω.val ⊆ faceTube h Q) {s : Finset (Fin d)} (hs : s.card ≤ k+1)
    (x : E d) (hg : ∀ i ∉ s, onMesh h (x i)) (v : Fin (k+1) → E d) (hv : ∀ i ∉ s, ∀ l, v l i = 0) :
    ω.val x v = sheetWeight h Q x *
      ω.val (faceInclusion h Q ((axisSection Q).proj x)) (fun j => (axisSection Q).incl ((axisSection Q).proj (v j))) := by
  let y := faceInclusion h Q ((axisSection Q).proj x)
  have off {z : E d} (hz : z ∉ faceTube h Q) : ω.val z = 0 :=
    image_eq_zero_of_notMem_tsupport (fun t => hz (hω t))
  by_cases ha : ∀ i ∈ activeAxes Q, ¬onMesh h (x i)
  · have H := active_eq_of_offGrid Q hs hg ha
    subst s
    by_cases matchPlane : onSheet h Q x
    · rw [show sheetWeight h Q x = 1 from (sheetWeight_one hh Q matchPlane).eq_of_nhds,one_mul,
        faceInclusion_proj_onSheet matchPlane]
      congr 1
      funext j
      exact (faceVector_proj Q (v j) (fun i hi => hv i hi j)).symm
    · have hn : x ∉ faceTube h Q := fun hx => matchPlane (fun i hi => faceTube_passive_grid hh hx hi (hg i hi))
      rw [off hn,show sheetWeight h Q x = 0 from (sheetWeight_zero hh Q hg matchPlane).eq_of_nhds,zero_mul]
      rfl
  · push Not at ha
    obtain ⟨i,hi,hg'⟩ := ha
    obtain ⟨j,rfl⟩ := axis_index Q hi
    have hgy : onMesh h (y (Q.dir j)) := by
      change onMesh h (faceInclusion h Q _ (Q.dir j))
      rwa [faceInclusion_active,axisSection_proj]
    rw [off (fun hx => faceTube_active_offGrid hh hx hi hg'),
      off (z := y) (fun hy => faceTube_active_offGrid hh hy hi hgy)]
    exact (mul_zero _).symm

/-- The compact projected current agrees with the original on tests localized to
the open face. Its boundary lives on the intrinsic mesh walls. -/
theorem exists_face_projection {d k} {h : ℝ} (hh : 0<h) (Q : Cube d (k+1))
    (T : Functional d (k+1)) (hn : normal T) (hs : support T ⊆ meshSkeleton h (k+1))
    (hb : support (bdry T) ⊆ meshSkeleton h k) :
    ∃ U : Functional (k+1) (k+1), normal U ∧ support (bdry U) ⊆ meshSkeleton h k ∧
      ∀ ω : Test d (k+1), tsupport ω.val ⊆ faceTube h Q → T ω = U (facePull h Q ω) := by
  let f := (axisSection Q).proj
  obtain ⟨r,hr⟩ := (support_compact hn).isBounded.subset_ball (0:E d)
  let b : ContDiffBump (0:E d) := ⟨|r|+1,|r|+2,by positivity,by linarith⟩
  have hball : support T ⊆ ball 0 b.rIn := hr.trans (ball_subset_ball (by change r ≤ |r|+1; linarith [le_abs_self r]))
  let χ := fun x => b x * sheetWeight h Q x
  have hχ : ContDiff ℝ (⊤:ℕ∞) χ := b.contDiff.mul (sheetWeight_smooth h Q)
  have hC : HasCompactSupport χ := b.hasCompactSupport.mul_right
  have hI (x) : χ x ∈ Icc 0 1 := ⟨mul_nonneg b.nonneg (sheetWeight_Icc h Q x).1,
    (mul_le_of_le_one_left (sheetWeight_Icc h Q x).1 b.le_one).trans (sheetWeight_Icc h Q x).2⟩
  let U := pushWithCut f f.contDiff χ hχ hC T
  refine ⟨U,normal_localized_push f f.contDiff χ hχ hC hI T hn,?_,?_⟩
  · intro y hy
    by_contra ho
    apply (notMem_support_iff _ _).mpr ⟨_,(isClosed_meshSkeleton hh k).isOpen_compl,ho,?_⟩ hy
    intro ζ hζ
    rw [show bdry U ζ = _ from bdry_localized_push_eval f f.contDiff χ hχ hC T hn ζ (by
      intro x hx hfx
      have hg := passive_onMesh_of_projection Q (hs hx) (hζ hfx)
      have e : χ =ᶠ[𝓝 x] sheetWeight h Q := by
        filter_upwards [b.eventuallyEq_one_of_mem_ball (hball hx)] with z hz
        change b z * _ = _; rw [show b z = 1 from hz,one_mul]
      by_cases hm : onSheet h Q x
      · exact Or.inr (e.trans (sheetWeight_one hh Q hm))
      · exact Or.inl (e.trans (sheetWeight_zero hh Q hg hm)))]
    apply eval_zero_off_support _ ζ (disjoint_left.mpr ?_)
    intro z hz ht
    obtain ⟨x,hx,rfl⟩ := support_pushWithCut f f.contDiff χ hχ hC (bdry T) (support_compact (normal_bdry hn)) ht
    exact hζ hz (projection_preserves_lower Q (hb hx))
  · intro ω hω
    have he : T ω = T (multiplyTest b b.contDiff ω) := by
      apply eval_eq_of_eq_on_support hn
      intro x hx
      change _ = b x • _
      rw [show b x = 1 from (b.eventuallyEq_one_of_mem_ball (hball hx)).eq_of_nhds,one_smul]
    rw [he]
    change T _ = T (pullTest f f.contDiff χ hχ hC (facePull h Q ω))
    apply sub_eq_zero.mp
    rw [←eval_test_sub]
    apply eval_zero_of_tangent_vanishing hh T hn hs
    intro s hsc x hg v hv
    change b x * ω.val x v - χ x * ω.val (faceInclusion h Q (f x))
      (fun j => (axisSection Q).incl ((fderiv ℝ f x) (v j))) = 0
    rw [f.fderiv]
    change _ - (b x * sheetWeight h Q x) * _ = 0
    rw [mul_assoc,←face_tangent_eval hh Q ω hω hsc x hg v hv,sub_self]

end FIFN.Euclidean
