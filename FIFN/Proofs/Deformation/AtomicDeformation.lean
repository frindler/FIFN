module
public import FIFN.Proofs.Deformation.SmoothDeformationIntegrality
public import FIFN.Proofs.Deformation.DeformationHomotopyLimit

/-! # Integrality of the limiting boundary sweep for one-dimensional currents

An integral zero-current is a finite sum of integer point masses. The sweep of
each point is its oriented segment. Along the ultrafilter defining the projected
current, the endpoints converge in a compact ball, and the segment evaluations
converge with them.
-/
@[expose] public section
noncomputable section
open scoped BigOperators Classical NNReal ENNReal Topology
open Set Filter MeasureTheory
namespace FIFN.Euclidean

private theorem finite_atom_evaluations {d} {T : Functional d 0} (hT : integerRectifiable T) :
    ∃ (s : Finset ℕ) (p : ℕ → E d) (m : ℕ → ℤ),
      ∀ ω : Test d 0, T ω = ∑ i ∈ s, (m i : ℝ)*ω.val (p i) 0 := by
  obtain ⟨g,θ,_,_,_,hA,hev⟩ := hT
  let m i := θ i 0
  have hJ (l : ℕ) : jacobian (g l) 0 = 1 := by
    exact (congrArg Real.sqrt (Matrix.det_isEmpty (A := fun i j : Fin 0 => inner ℝ (frame (g l) 0 i) (frame (g l) 0 j)))).trans Real.sqrt_one
  have hm : Summable (fun i => |(m i : ℝ)|) := by
    simpa [volume_euclideanSpace_eq_dirac (Fin 0),integral_dirac,hJ,m] using hA
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hm.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one))
  have hz i (hi : N ≤ i) : m i = 0 := by
    have H : |(m i : ℝ)| < 1 := hN i hi
    have h' : |m i| < 1 := by exact_mod_cast H
    have hh := abs_lt.mp (show |m i| < (1:ℤ) from h')
    omega
  refine ⟨Finset.range N,fun i => g i 0,m,?_⟩
  intro ω
  have he : HasSum (fun i => (m i : ℝ)*ω.val (g i 0) 0) (T ω) := by
    apply (hev ω).congr_fun
    intro i
    rw [volume_euclideanSpace_eq_dirac (Fin 0),integral_dirac]
    rw [show frame (g i) 0 = 0 from Subsingleton.elim ..]
  rw [←he.tsum_eq]
  apply tsum_eq_sum
  intro i hi
  simp [hz i (by simpa using hi)]

private def segmentPair {d} (ω : Test d 1) (p y : E d) (t : ℝ) :=
  ω.val (p+t • (y-p)) (fun _ => y-p)

private theorem continuous_segment_pair {d} (ω : Test d 1) (p : E d) :
    Continuous (fun z : E d × ℝ => segmentPair ω p z.1 z.2) := by
  unfold segmentPair
  exact covector_eval_continuous.comp
    ((ω.property.1.continuous.comp (continuous_const.add (continuous_snd.smul
      (continuous_fst.sub continuous_const)))).prodMk (continuous_pi (fun _ => continuous_fst.sub continuous_const)))

private theorem sweep_points_eval {d} {T : Functional d 0} (hT : normal T)
    (s : Finset ℕ) (p : ℕ → E d) (m : ℕ → ℤ)
    (he : ∀ ω : Test d 0, T ω = ∑ i ∈ s, (m i : ℝ)*ω.val (p i) 0)
    {f : E d → E d} (hf : ContDiff ℝ (⊤:ℕ∞) f) (b : ContDiffBump (0:E d)) (ω : Test d 1) :
    straightHomotopy hf b T (mass_finite hT) ω =
      ∑ i ∈ s, ((m i : ℝ)*b (p i)) * ∫ t in (0:ℝ)..1, segmentPair ω (p i) (f (p i)) t := by
  let A i (t : ℝ) := ((m i : ℝ)*b (p i)) * segmentPair ω (p i) (f (p i)) t
  have hA i : Continuous (A i) := continuous_const.mul
    ((continuous_segment_pair ω (p i)).comp (continuous_const.prodMk continuous_id))
  change (∫ t in (0:ℝ)..1, T (timeTest _ t _)) = _
  calc
    _ = ∫ t in (0:ℝ)..1, ∑ i ∈ s, A i t := by
      apply intervalIntegral.integral_congr
      intro t ht
      dsimp only
      rw [he]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [straightPull_zeroDegree_value hf b (by simpa using ht)]
      exact (mul_assoc _ _ _).symm
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum (fun i _ => (hA i).intervalIntegrable ..)]
      apply Finset.sum_congr rfl
      intro i _
      exact intervalIntegral.integral_const_mul _ _

private theorem exists_smooth_interpolant {d} (s : Finset (E d)) (y : E d → E d) :
    ∃ g : E d → E d, ContDiff ℝ (⊤:ℕ∞) g ∧ ∀ p ∈ s, g p = y p := by
  have h (p : E d) : ∃ b : ContDiffBump p, ∀ x ∈ s, x ≠ p → b x = 0 := by
    have hU : (↑(s.erase p) : Set (E d))ᶜ ∈ 𝓝 p := (s.erase p).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp)
    obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp hU
    let b : ContDiffBump p := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
    refine ⟨b,?_⟩
    intro x hx hn
    apply b.zero_of_le_dist
    exact le_of_not_gt fun h => (hb (Metric.mem_ball.mpr h)) (Finset.mem_erase.mpr ⟨hn,hx⟩)
  choose b hb using h
  let g x := ∑ p ∈ s, b p x • y p
  refine ⟨g,ContDiff.sum (fun p _ => (b p).contDiff.smul contDiff_const),?_⟩
  intro p hp
  change ∑ z ∈ s, b z p • y z = y p
  rw [Finset.sum_eq_single_of_mem p hp (fun z _ hz => by rw [hb z p hp hz.symm,zero_smul])]
  rw [(b p).one_of_mem_closedBall (Metric.mem_closedBall_self (b p).rIn_pos.le),one_smul]

/-- Any weak limit of straight homotopies of an integral zero-current with
uniformly bounded displacement is integral. The maps need no common derivative bound. -/
theorem integral_limit_straight_zeroDegree {ι : Type*} (u : Ultrafilter ι) {d}
    {T : Functional d 0} (hT : integral T) (b : ContDiffBump (0:E d))
    (hs : support T ⊆ Metric.ball 0 b.rIn) (f : ι → E d → E d)
    (hf : ∀ i, ContDiff ℝ (⊤:ℕ∞) (f i)) {r : ℝ} (hr : ∀ i x, ‖f i x-x‖ ≤ r)
    {Q : Functional d 1} (hq : ∀ ω, Tendsto
      (fun i => -(straightHomotopy (hf i) b T (mass_finite hT.1) ω)) u (𝓝 (Q ω))) : integral Q := by
  obtain ⟨s,p,m,he⟩ := finite_atom_evaluations hT.2
  have hx (x : E d) : ∃ y, Tendsto (fun i => f i x) u (𝓝 y) := by
    obtain ⟨y,_,hy⟩ := (isCompact_closedBall x r).ultrafilter_le_nhds' (u.map (fun i => f i x))
      (show ∀ᶠ i in (u : Filter ι), f i x ∈ Metric.closedBall x r from
        Eventually.of_forall fun i => Metric.mem_closedBall.mpr (by simpa [dist_eq_norm] using hr i x))
    exact ⟨y,hy⟩
  choose y hy using hx
  obtain ⟨g,hg,hgp⟩ := exists_smooth_interpolant (s.image p) y
  have heq : Q = -straightHomotopy hg b T (mass_finite hT.1) := by
    ext ω
    apply tendsto_nhds_unique (hq ω)
    apply Filter.Tendsto.neg
    simp_rw [sweep_points_eval hT.1 s p m he]
    apply tendsto_finsetSum
    intro j hj
    rw [hgp (p j) (Finset.mem_image_of_mem p hj)]
    exact ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_segment_pair ω (p j)) 0 1).continuousAt.tendsto.comp (hy (p j))).const_mul _
  rw [heq]
  exact integral_neg (straightHomotopy_integral hg b hT hs)

end FIFN.Euclidean
