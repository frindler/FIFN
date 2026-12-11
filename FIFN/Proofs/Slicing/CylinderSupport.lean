module

public import FIFN.Proofs.Slicing.Cylinder

/-! # Compact support of cylinders and currents embedded at fixed times -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal
open Set MeasureTheory
namespace FIFN.Euclidean

theorem timeTest_tsupport {d j k} (A : Covector (d+1) j →L[ℝ] Covector d k)
    (t : ℝ) (ω : Test (d+1) j) :
    tsupport (timeTest A t ω).val ⊆ (spaceTime t) ⁻¹' tsupport ω.val := by
  apply closure_minimal _ ((isClosed_tsupport _).preimage
    ((spaceTime_smooth.comp (contDiff_const.prodMk contDiff_id)).continuous))
  intro x hx
  apply subset_tsupport
  change ω.val (spaceTime t x) ≠ 0
  intro hz
  exact hx (by change A (ω.val (spaceTime t x)) = 0; rw [hz,map_zero])

theorem spaceTime_recover {d} (z : E (d+1)) : spaceTime (z 0) (spaceProj d z) = z := by
  ext i; cases i using Fin.cases <;> rfl

theorem compact_support_of_timeTest {d j k} (T : Functional d k) (hT : IsCompact (support T))
    (A : Covector (d+1) j →L[ℝ] Covector d k) (K : Set ℝ) (hK : IsCompact K)
    (U : Functional (d+1) j)
    (he : ∀ ω, (∀ t∈K, T (timeTest A t ω)=0) → U ω=0) : IsCompact (support U) := by
  let F : ℝ × E d → E (d+1) := Function.uncurry spaceTime
  apply ((hK.prod hT).image spaceTime_smooth.continuous).of_isClosed_subset (isClosed_support U)
  intro z hz
  by_cases htime : z 0∈K
  · have hspace : spaceProj d z ∈ support T := by
      by_contra hn
      obtain ⟨V,hVo,hzV,hV⟩ := (notMem_support_iff T _).mp hn
      apply ((notMem_support_iff U z).mpr ⟨(spaceProj d) ⁻¹' V,hVo.preimage (spaceProj d).continuous,hzV,?_⟩) hz
      intro ω hω
      apply he ω
      intro t _
      exact hV _ (fun x hx => (show spaceProj d (spaceTime t x) ∈ V from hω (timeTest_tsupport A t ω hx)))
    exact ⟨(z 0,spaceProj d z),⟨htime,hspace⟩,spaceTime_recover z⟩
  · let τ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin (d+1)) 0
    apply False.elim
    apply ((notMem_support_iff U z).mpr ⟨τ ⁻¹' Kᶜ,hK.isClosed.isOpen_compl.preimage τ.continuous,htime,?_⟩) hz
    intro ω hω
    apply he ω
    intro t ht
    have H : timeTest A t ω = 0 := by
      apply Subtype.ext; funext x
      change A (ω.val (spaceTime t x)) = 0
      have hz' : ω.val (spaceTime t x) = 0 := by
        by_contra hn
        exact (hω (subset_tsupport _ hn)) ht
      simp [hz']
    simp [H]

theorem cylinder_support_compact {d k} {T : Functional d k} (hT : normal T) :
    IsCompact (support (cylinder T (mass_finite hT))) := by
  apply compact_support_of_timeTest T (support_compact hT) (contractedForm d k) (Icc 0 1) isCompact_Icc
  intro ω hω
  change (∫ t in (0:ℝ)..1, T (timeTest _ t ω)) = 0
  rw [intervalIntegral.integral_of_le zero_le_one]
  exact setIntegral_eq_zero_of_forall_eq_zero (fun x hx => hω x ⟨hx.1.le,hx.2⟩)

theorem timeEmbed_support_compact {d k} {T : Functional d k} (hT : normal T) (t : ℝ) :
    IsCompact (support (timeEmbed t T)) :=
  compact_support_of_timeTest T (support_compact hT) (spatialForm d k) {t} isCompact_singleton _
    (fun _ h => h t rfl)

end FIFN.Euclidean
