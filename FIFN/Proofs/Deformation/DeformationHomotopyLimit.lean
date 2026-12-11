module
public import FIFN.Proofs.Deformation.StraightHomotopy

/-! # Limits of the homotopy terms in a cubical deformation

The projected current and both homotopies use the same ultrafilter.
The decomposition follows by evaluating the smooth homotopy formula on each test.
-/
@[expose] public section
noncomputable section
open scoped Classical NNReal ENNReal Topology
open Set Filter MeasureTheory
namespace FIFN.Euclidean

theorem exists_limit_of_bounded_mass {ι : Type*} (u : Ultrafilter ι)
    {d k} (T : ι → Functional d k) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hm : ∀ i, mass (T i) ≤ M) :
    ∃ S : Functional d k, (∀ ω, Tendsto (fun i => T i ω) u (𝓝 (S ω))) ∧ mass S ≤ M := by
  have hx (ω : Test d k) : ∃ a : ℝ, Tendsto (fun i => T i ω) u (𝓝 a) := by
    obtain ⟨C,hC⟩ := ω.property.2.exists_bound_of_continuous ω.property.1.continuous
    have hC₀ := (norm_nonneg _).trans (hC 0)
    let B := M.toReal*C
    have hb (i) : |T i ω| ≤ B := (abs_eval_le ((hm i).trans_lt hM.lt_top).ne ω hC₀ hC).trans
      (mul_le_mul_of_nonneg_right (ENNReal.toReal_mono hM (hm i)) hC₀)
    obtain ⟨a,_,ha⟩ := (isCompact_Icc (a := -B) (b := B)).ultrafilter_le_nhds'
      (u.map (fun i => T i ω)) (show ∀ᶠ i in (u : Filter ι), T i ω ∈ Icc (-B) B from
        Eventually.of_forall fun i => abs_le.mp (hb i))
    exact ⟨a,ha⟩
  choose v hv using hx
  let S : Functional d k := {
    toFun := v
    map_add' := fun ω η => tendsto_nhds_unique (hv (ω+η)) (by simpa using (hv ω).add (hv η))
    map_smul' := fun c ω => tendsto_nhds_unique (hv (c • ω)) (by simpa using (hv ω).const_smul c) }
  refine ⟨S,hv,iSup_le fun ω => iSup_le fun hω => ?_⟩
  apply le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hv ω).abs)
  exact Eventually.of_forall fun i => (eval_le_mass (T i) ω hω).trans (hm i)

theorem deformation_support_limit_in_closed {ι : Type*} {l : Filter ι} [NeBot l]
    {d k} {S : Functional d k} {T : ι → Functional d k}
    (ht : ∀ ω, Tendsto (fun i => T i ω) l (𝓝 (S ω))) {K : Set (E d)} (hK : IsClosed K)
    (hs : ∀ i, support (T i) ⊆ K) : support S ⊆ K := by
  intro x hx
  by_contra hn
  apply (notMem_support_iff _ _).mpr ⟨Kᶜ,hK.isOpen_compl,hn,?_⟩ hx
  intro ω hω
  apply tendsto_nhds_unique (ht ω)
  apply tendsto_const_nhds.congr'
  exact Eventually.of_forall fun i => (eval_zero_off_support (T i) ω
    (disjoint_left.mpr fun z hz h => hω hz (hs i h))).symm

theorem support_straightHomotopy_in_thickening {d k} {f : E d → E d}
    (hf : ContDiff ℝ (⊤:ℕ∞) f) (b : ContDiffBump (0:E d)) {T : Functional d k}
    (hT : normal T) {r : ℝ} (hr : ∀ x ∈ support T, ‖f x-x‖ ≤ r) :
    support (straightHomotopy hf b T (mass_finite hT)) ⊆ Metric.cthickening r (support T) := by
  intro z hz
  obtain ⟨⟨t,x⟩,⟨ht,hx⟩,rfl⟩ := support_straightHomotopy hf b hT hz
  apply Metric.mem_cthickening_of_dist_le _ x r _ hx
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hr x hx)

/-- Suppose the smooth projections of a normal current converge to a normal
current along a given ultrafilter. Uniform mass bounds for the two straight
homotopies give normal correction currents, retaining both bounds and the
support estimate. The correction of the boundary stays near the boundary itself. -/
theorem exists_straight_deformation_limit {ι : Type*} (u : Ultrafilter ι) {d k}
    {R P : Functional d (k+1)} (hR : normal R) (hP : normal P)
    (b : ContDiffBump (0:E d)) (hs : support R ⊆ Metric.ball 0 b.rIn)
    (f : ι → E d → E d) (hf : ∀ i, ContDiff ℝ (⊤:ℕ∞) (f i))
    (hp : ∀ ω, Tendsto (fun i => pushWithCut _ (hf i) b b.contDiff b.hasCompactSupport R ω) u (𝓝 (P ω)))
    {A B : ℝ≥0∞} (hA : A ≠ ⊤) (hB : B ≠ ⊤)
    (hX : ∀ i, mass (straightHomotopy (hf i) b R (mass_finite hR)) ≤ A)
    (hQ : ∀ i, mass (straightHomotopy (hf i) b (bdry R) (mass_finite (normal_bdry hR))) ≤ B)
    {r : ℝ} (hr : ∀ i x, x ∈ support R → ‖f i x-x‖ ≤ r) :
    ∃ (Q : Functional d (k+1)) (X : Functional d (k+2)),
      R = P+Q+bdry X ∧ normal Q ∧ normal X ∧ mass Q ≤ B ∧ mass X ≤ A ∧
      support Q ⊆ Metric.cthickening r (support (bdry R)) ∧
      support X ⊆ Metric.cthickening r (support R) ∧
      (∀ ω, Tendsto (fun i => -(straightHomotopy (hf i) b (bdry R) (mass_finite (normal_bdry hR)) ω)) u (𝓝 (Q ω))) ∧
      (∀ ω, Tendsto (fun i => -(straightHomotopy (hf i) b R (mass_finite hR) ω)) u (𝓝 (X ω))) := by
  let H i := straightHomotopy (hf i) b R (mass_finite hR)
  let J i := straightHomotopy (hf i) b (bdry R) (mass_finite (normal_bdry hR))
  obtain ⟨X,hx,mx⟩ := exists_limit_of_bounded_mass u (fun i => -H i) hA (by simpa [H] using hX)
  obtain ⟨Q,hq,mq⟩ := exists_limit_of_bounded_mass u (fun i => -J i) hB (by simpa [J] using hQ)
  have he : R = P+Q+bdry X := by
    ext ω
    apply tendsto_nhds_unique (f := fun _ : ι => R ω) (l := (u : Filter ι)) tendsto_const_nhds
    apply ((hp ω).add (hq ω) |>.add (hx (exterior ω))).congr'
    apply Eventually.of_forall
    intro i
    have h := DFunLike.congr_fun (bdry_straightHomotopy (hf i) b hR hs) ω
    change H i (exterior ω) = _ - R ω - J i ω at h
    change _ + -(J i ω) + -(H i (exterior ω)) = R ω
    linarith
  have sX : support X ⊆ Metric.cthickening r (support R) :=
    deformation_support_limit_in_closed hx Metric.isClosed_cthickening fun i => by
      rw [support_neg]; exact support_straightHomotopy_in_thickening (hf i) b hR (hr i)
  have sQ : support Q ⊆ Metric.cthickening r (support (bdry R)) :=
    deformation_support_limit_in_closed hq Metric.isClosed_cthickening fun i => by
      rw [support_neg]; exact support_straightHomotopy_in_thickening (hf i) b (normal_bdry hR)
        (fun x h => hr i x (support_bdry_subset R h))
  have eQ : bdry Q = bdry R-bdry P := by
    have h := congrArg bdry he
    simp only [bdry_add,bdry_bdry,add_zero] at h
    rw [h]; abel
  have eX : bdry X = R-P-Q := by rw [he]; abel
  have msub {j} (U V : Functional d j) (mU : mass U ≠ ⊤) (mV : mass V ≠ ⊤) : mass (U-V) ≠ ⊤ := by
    rw [sub_eq_add_neg]
    exact ((mass_add _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨mU.lt_top,by simpa using mV.lt_top⟩)).ne
  refine ⟨Q,X,he,⟨?_,(mq.trans_lt hB.lt_top).ne,?_⟩,⟨?_,(mx.trans_lt hA.lt_top).ne,?_⟩,mq,mx,sQ,sX,hq,hx⟩
  · exact ((support_compact (normal_bdry hR)).cthickening (r := r)).of_isClosed_subset (isClosed_support Q) sQ
  · rw [eQ]; exact msub _ _ hR.2.2 hP.2.2
  · exact ((support_compact hR).cthickening (r := r)).of_isClosed_subset (isClosed_support X) sX
  · rw [eX]; exact msub _ _ (msub _ _ (mass_finite hR) (mass_finite hP)) (mq.trans_lt hB.lt_top).ne

end FIFN.Euclidean
