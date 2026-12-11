module

public import FIFN.Proofs.Deformation.FaceCurrent
public import FIFN.Proofs.Deformation.LocalDeformation

/-! # Deformation to the boundary of a single cube, relative to its frontier -/
@[expose] public section
noncomputable section
open scoped NNReal ENNReal Topology BigOperators
open Set Metric Filter MeasureTheory
namespace FIFN.Euclidean

/-- Radial segments to the origin stay inside the same cube. -/
theorem support_faceCone {d k} {T : Functional d k} (hT : normal T)
    (hs : support T ⊆ centeredFace 0) :
    support (radialCone (faceCut d) T (mass_finite hT)) ⊆ centeredFace 0 := by
  intro z hz
  obtain ⟨u,hu,rfl⟩ := support_pushWithCut _ _ _ _ _ _ (cylinder_support_compact hT) hz
  obtain ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩ := cylinder_support_subset hT hu
  intro i
  have H : |x i| ≤ 1 := by simpa using hs hx i
  change |(radialMap (0:E d) (spaceTime t x)) i + (0:E d) i| ≤ 1
  simpa [radialMap,abs_mul,abs_of_nonneg ht.1] using (mul_le_of_le_one_left (abs_nonneg (x i)) ht.2).trans H

private theorem sub_support_in {d p} {T U : Functional d p} {F : Set (E d)}
    (hT : support T ⊆ F) (hU : support U ⊆ F) : support (T-U) ⊆ F := by
  rw [sub_eq_add_neg]
  exact (support_add_subset _ _).trans (union_subset hT ((support_neg U).symm ▸ hU))

private theorem faceCone_zero {d k} (h : mass (0 : Functional d k) ≠ ⊤) :
    radialCone (faceCut d) (0 : Functional d k) h = 0 := by
  ext ω
  change (∫ _ in (0:ℝ)..1, (0:ℝ)) = 0
  simp

/-- A relative cycle can be moved onto the frontier while leaving its boundary
unchanged. A normal filling of the difference stays inside the cube. -/
theorem relative_face_deformation {d k} (hk : k+1 < d) :
    ∃ C : ℝ≥0, ∀ (T : Functional d (k+1)), normal T → support T ⊆ centeredFace 0 →
      support (bdry T) ⊆ frontier (centeredFace 0) →
      ∃ (U : Functional d (k+1)) (X : Functional d (k+2)),
        normal U ∧ normal X ∧ support U ⊆ frontier (centeredFace 0) ∧
        support X ⊆ centeredFace 0 ∧ bdry U = bdry T ∧ T = U + bdry X ∧
        mass U ≤ C*mass T ∧ mass X ≤ C*mass T := by
  obtain ⟨A,hA⟩ := exists_normal_face_projection hk
  let B := (faceCut d).rOut.toNNReal
  refine ⟨max A (B*(1+A)),?_⟩
  intro T hT hs hb
  obtain ⟨a,ha,U,hU,hUs,hm,_,_,hlim⟩ := hA T hT hs
  have hbd : bdry U = bdry T := by
    ext ω
    have h := hlim ω
    simp only [facePushSeq_eq_of_support_frontier ha hb] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  let D := T-U
  have hD := normal_sub hT hU
  have hDs : support D ⊆ centeredFace 0 := sub_support_in hs (hUs.trans (frontier_centeredFace_subset d))
  have hball := hDs.trans (centeredFace_subset_faceCut d)
  let X := radialCone (faceCut d) D (mass_finite hD)
  have hbdD : bdry D = 0 := by simp [D,hbd]
  have hX : bdry X = D := by
    rw [show X = _ from rfl,bdry_radialCone _ _ hD hball]
    have he : radialCone (faceCut d) (bdry D) (mass_finite (normal_bdry hD)) = 0 := by
      generalize_proofs h
      revert h; rw [hbdD]; exact faceCone_zero
    rw [he,sub_zero]
  refine ⟨U,X,hU,radialCone_normal _ hD hball,hUs,support_faceCone hD hDs,hbd,
    by rw [hX]; dsimp [D]; abel,hm.trans (mul_le_mul_left (by exact_mod_cast le_max_left A (B*(1+A))) _),?_⟩
  apply (mass_radialCone _ D _).trans
  calc
    _ ≤ (B : ℝ≥0∞)*(mass T + A*mass T) := by
      rw [show (B:ℝ≥0∞) = ENNReal.ofReal (faceCut d).rOut from rfl]
      exact mul_le_mul_right ((mass_sub T U).trans (add_le_add le_rfl hm)) _
    _ = ((B*(1+A) : ℝ≥0):ℝ≥0∞)*mass T := by push_cast; ring
    _ ≤ _ := mul_le_mul_left (by exact_mod_cast le_max_right A (B*(1+A))) _


/-- Image of an integral zero-current under the singular face projection:
each atom moves to the radial image of its location with the same integer weight. -/
theorem facePush_atoms_tendsto {d} {a : E d} (ha : ‖a‖ ≤ 1/2) (w : E d →₀ ℤ)
    (hs : support (atomCurrent w) ⊆ centeredFace 0) (ω : Test d 0) :
    Tendsto (fun n => facePushSeq ha (atomCurrent w) n ω) atTop
      (𝓝 ((∑ x ∈ w.support, (w x:ℝ) • pointCurrent (singularFaceMap a x)) ω)) := by
  have hval (n : ℕ) : facePushSeq ha (atomCurrent w) n ω =
      ∑ x ∈ w.support, (w x:ℝ) * ω.val (relativeFaceMap a n x) 0 := by
    rw [show facePushSeq ha (atomCurrent w) n ω = atomCurrent w _ from rfl,atomCurrent_apply]
    apply Finset.sum_congr rfl
    intro x hx
    have hc := ((faceCut d).eventuallyEq_one_of_mem_ball (centeredFace_subset_faceCut d
      (hs (by rwa [support_atomCurrent])))).eq_of_nhds
    change (w x:ℝ) * ((faceCut d) x * ω.val (relativeFaceMap a n x) _) = _
    rw [show (faceCut d) x = 1 from hc,one_mul]
    congr 2
    exact Subsingleton.elim _ _
  simp only [hval,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  apply tendsto_finsetSum
  intro x _
  apply Tendsto.const_mul
  have hω : Continuous (fun y => ω.val y (0 : Fin 0 → E d)) :=
    (ContinuousAlternatingMap.apply ℝ (E d) ℝ (0 : Fin 0 → E d)).continuous.comp ω.property.1.continuous
  exact (hω.tendsto _).comp (relativeFaceMap_tendsto ha x)

/-- Integrality of the limiting boundary in degree zero follows from its explicit
atomic description, including when two atoms acquire the same image. -/
theorem integral_of_facePush_zero_limit {d} {a : E d} (ha : ‖a‖ ≤ 1/2)
    {T U : Functional d 0} (hi : integral T) (hs : support T ⊆ centeredFace 0)
    (hlim : ∀ ω, Tendsto (fun n => facePushSeq ha T n ω) currentLimitFilter (𝓝 (U ω))) : integral U := by
  obtain ⟨w,rfl⟩ := exists_atoms hi.2
  have he : U = ∑ x ∈ w.support, (w x:ℝ) • pointCurrent (singularFaceMap a x) := by
    ext ω
    exact tendsto_nhds_unique (hlim ω) ((facePush_atoms_tendsto ha w hs ω).mono_left currentLimitFilter_le)
  rw [he]
  apply integral_current_sum
  intro x _
  rw [Int.cast_smul_eq_zsmul ℝ (w x) (pointCurrent (singularFaceMap a x))]
  exact integral_zsmul (point_integral _) _

/-- Fill the difference between a current and its face projection by a radial
cone inside the cube. If the two boundaries are integral, the boundary error
is integral as well. -/
theorem face_projection_errors {d k} {T U : Functional d (k+1)} (hT : normal T) (hU : normal U)
    (hsT : support T ⊆ centeredFace 0) (hsU : support U ⊆ centeredFace 0) :
    ∃ (Q : Functional d (k+1)) (X : Functional d (k+2)),
      normal Q ∧ normal X ∧ T = U + Q + bdry X ∧
      (integral (bdry T) → integral (bdry U) → integral Q) ∧
      support Q ⊆ centeredFace 0 ∧ support X ⊆ centeredFace 0 ∧
      mass Q ≤ ENNReal.ofReal (faceCut d).rOut * (mass (bdry T) + mass (bdry U)) ∧
      mass X ≤ ENNReal.ofReal (faceCut d).rOut * (mass T + mass U) := by
  let D := T-U
  have hD : normal D := normal_sub hT hU
  have hsD := sub_support_in hsT hsU
  have hB := normal_bdry hD
  have hsB := (support_bdry_subset D).trans hsD
  let Q := radialCone (faceCut d) (bdry D) (mass_finite hB)
  let X := radialCone (faceCut d) D (mass_finite hD)
  have hnX : normal X := radialCone_normal _ hD (hsD.trans (centeredFace_subset_faceCut d))
  have hx : bdry X = D-Q := bdry_radialCone _ _ hD (hsD.trans (centeredFace_subset_faceCut d))
  have hnQ : normal Q := by
    have he : Q = D-bdry X := by rw [hx]; abel
    exact he ▸ normal_sub hD (normal_bdry hnX)
  refine ⟨Q,X,hnQ,hnX,by rw [hx]; dsimp [D]; abel,?_,support_faceCone hB hsB,support_faceCone hD hsD,?_,?_⟩
  · intro hiT hiU
    exact radialCone_integral _ (integral_sub hiT hiU) (hsB.trans (centeredFace_subset_faceCut d))
  · exact (mass_radialCone _ (bdry D) _).trans (mul_le_mul_right (mass_sub (bdry T) (bdry U)) _)
  · exact (mass_radialCone _ D _).trans (mul_le_mul_right (mass_sub T U) _)


/-- In degree one the boundary error of a single deformation step is integral
for every integral boundary, including endpoints in the interior of the face. -/
theorem one_face_deformation_integral_endpoints {d} (hd : 1 < d) :
    ∃ C : ℝ≥0, ∀ (T : Functional d 1), normal T → integral (bdry T) → support T ⊆ centeredFace 0 →
      ∃ (U Q : Functional d 1) (X : Functional d 2), normal U ∧ integral (bdry U) ∧ integral Q ∧ normal X ∧
        support U ⊆ frontier (centeredFace 0) ∧ support Q ⊆ centeredFace 0 ∧ support X ⊆ centeredFace 0 ∧
        T = U + Q + bdry X ∧ mass U ≤ C*mass T ∧ mass (bdry U) ≤ C*mass (bdry T) ∧
        mass Q ≤ C*mass (bdry T) ∧ mass X ≤ C*mass T := by
  obtain ⟨A,hA⟩ := exists_normal_face_projection (k := 0) hd
  let B := (faceCut d).rOut.toNNReal
  let C := max A (B*(1+A))
  refine ⟨C,?_⟩
  intro T hT hi hs
  obtain ⟨a,ha,U,hU,hUs,hm,hb,_,hlim⟩ := hA T hT hs
  have hUi := integral_of_facePush_zero_limit ha hi ((support_bdry_subset T).trans hs) hlim
  obtain ⟨Q,X,_,hX,he,hQi,hsQ,hsX,hQm,hXm⟩ :=
    face_projection_errors hT hU hs (hUs.trans (frontier_centeredFace_subset d))
  have hAC : (A:ℝ≥0∞) ≤ C := by exact_mod_cast le_max_left A (B*(1+A))
  have H {m u : ℝ≥0∞} (hu : u ≤ A*m) : ENNReal.ofReal (faceCut d).rOut*(m+u) ≤ C*m := by
    calc
      _ ≤ (B:ℝ≥0∞)*(m+A*m) := mul_le_mul_right (add_le_add le_rfl hu) _
      _ = ((B*(1+A) : ℝ≥0):ℝ≥0∞)*m := by push_cast; ring
      _ ≤ _ := mul_le_mul_left (by exact_mod_cast le_max_right A (B*(1+A))) _
  exact ⟨U,Q,X,hU,hUi,hQi hi hUi,hX,hUs,hsQ,hsX,he,hm.trans (mul_le_mul_left hAC _),
    hb.trans (mul_le_mul_left hAC _),hQm.trans (H hb),hXm.trans (H hm)⟩

theorem relative_face : Challenge.relativeFaceDeformation := by
  intro d k hk
  simpa [centeredFace] using relative_face_deformation hk

theorem face_integral_endpoints : Challenge.faceDeformationIntegralEndpoints := by
  intro d hd
  simpa [centeredFace] using one_face_deformation_integral_endpoints hd

end FIFN.Euclidean
