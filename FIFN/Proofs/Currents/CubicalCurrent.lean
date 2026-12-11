module

public import FIFN.Proofs.Currents.Stokes

/-! # Normal cubical currents and integer multiplicities -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal
open MeasureTheory Set
namespace FIFN.Euclidean

theorem chainCurrent_support_compact {d k} (h : ℝ) (P : Chain d k ℝ) :
    IsCompact (support (chainCurrent h P)) := by
  induction P using Finsupp.induction_linear with
  | zero => simp [support_zero]
  | add X Y hx hy =>
    rw [chainCurrent_add]
    exact (hx.union hy).of_isClosed_subset (isClosed_support _) (support_add_subset _ _)
  | single Q a =>
    let K := cubeChart h Q '' unitBox k
    have hK : IsCompact K := (unitBox_compact k).image (cubeChart_continuous h Q)
    apply hK.of_isClosed_subset (isClosed_support _)
    intro x hx
    by_contra hxK
    apply (notMem_support_iff _ x).mpr ⟨Kᶜ,hK.isClosed.isOpen_compl,hxK,?_⟩ hx
    intro ω hω
    rw [chainCurrent_single]
    change a * cubeEval h Q ω = 0
    rw [cubeEval_eq]
    suffices hi : (∫ t in unitBox k, ω.val (cubeChart h Q t) (cubeFrame Q)) = 0 by simp [hi]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro t ht
    have hnot : cubeChart h Q t ∉ tsupport ω.val := fun e => (hω e) ⟨t,ht,rfl⟩
    rw [image_eq_zero_of_notMem_tsupport hnot]
    rfl

theorem chainCurrent_normal {d k} {h : ℝ} (hh : 0 ≤ h) (P : Chain d k ℝ) : normal (chainCurrent h P) := by
  have finite {p} (A : Chain d p ℝ) : mass (chainCurrent h A) ≠ ⊤ :=
    ((chainCurrent_mass_le hh A).trans_lt ENNReal.ofReal_lt_top).ne
  cases k with
  | zero => exact ⟨chainCurrent_support_compact h P,finite P⟩
  | succ k => exact ⟨chainCurrent_support_compact h P,finite P,by rw [chainCurrent_stokes]; exact finite _⟩

theorem cubeChart_lipschitz {d k} (h : ℝ) (Q : Cube d k) : ∃ L, LipschitzWith L (cubeChart h Q) := by
  let A := (cubeDirections Q).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)).toContinuousLinearMap
  have he : cubeChart h Q = fun t => (h • WithLp.toLp 2 (fun a => (Q.base a : ℝ))) + (h • A) t := by
    funext t
    simp [cubeChart,A,cubeDirections_apply,smul_add]
  rw [he]
  exact ⟨_,(LipschitzWith.const _).add (h • A).lipschitzWith⟩

theorem frame_cubeChart {d k} (h : ℝ) (Q : Cube d k) (x : E k) (i : Fin k) :
    frame (cubeChart h Q) x i = h • cubeFrame Q i := by
  let L := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k => ℝ)
  have hd := (chart_hasFDerivAt h Q (L x)).comp x L.toContinuousLinearMap.hasFDerivAt
  change fderiv ℝ (chart h Q ∘ L) x (EuclideanSpace.single i 1) = _
  rw [hd.fderiv]
  change h • cubeDirections Q (Pi.single i 1) = _
  rw [cubeDirections_single]

theorem jacobian_cubeChart {d k} (h : ℝ) (Q : Cube d k) (x : E k) :
    jacobian (cubeChart h Q) x = jacobian (cubeChart h Q) 0 := by
  simp [jacobian,frame_cubeChart]

/-- An integral coefficient is the constant integer multiplicity on the unit parameter box. -/
theorem cubeCurrent_integerRectifiable {d k} (h : ℝ) (Q : Cube d k) (a : ℤ) :
    integerRectifiable ((a : ℝ) • cubeCurrent h Q) := by
  let θ (x : E k) : ℤ := if x ∈ unitBox k then a else 0
  have hs := (unitBox_compact k).measurableSet
  have hθ : (fun x => (θ x : ℝ)) = (unitBox k).indicator (fun _ => (a : ℝ)) := by
    funext x; by_cases hx : x ∈ unitBox k <;> simp [θ,hx]
  have ha : (fun x => |(θ x : ℝ)| * jacobian (cubeChart h Q) x) =
      (unitBox k).indicator (fun _ => |(a : ℝ)| * jacobian (cubeChart h Q) 0) := by
    funext x; by_cases hx : x ∈ unitBox k <;> simp [θ,hx,jacobian_cubeChart h Q x]
  refine ⟨fun _ => cubeChart h Q,fun n => if n=0 then θ else 0,fun _ => cubeChart_lipschitz h Q,?_,?_,?_,?_⟩
  · intro n
    by_cases hn : n=0
    · simp only [hn,ite_true,hθ]
      exact (integrableOn_const (by simp : volume (unitBox k) ≠ ⊤)).integrable_indicator hs
    · simp [hn]
  · intro n
    by_cases hn : n=0
    · simp only [hn,ite_true,ha]
      exact (integrableOn_const (by simp : volume (unitBox k) ≠ ⊤)).integrable_indicator hs
    · simp [hn]
  · apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    simp_all
  · intro ω
    apply (hasSum_ite_eq (0 : ℕ) (((a : ℝ) • cubeCurrent h Q) ω)).congr_fun
    intro n
    by_cases hn : n=0
    · subst n
      simp only [ite_true]
      change _ = (a : ℝ) * cubeEval h Q ω
      rw [cubeEval_eq]
      have he : (fun x : E k => (θ x : ℝ) *
          ω.val (cubeChart h Q x) (frame (cubeChart h Q) x)) =
          (unitBox k).indicator (fun x => (a : ℝ) * (h^k * ω.val (cubeChart h Q x) (cubeFrame Q))) := by
        funext x
        by_cases hx : x ∈ unitBox k
        · simp only [θ,hx,ite_true,Set.indicator_of_mem]
          congr 1
          have hm := (ω.val (cubeChart h Q x)).toAlternatingMap.map_smul_univ
            (fun _ : Fin k => h) (cubeFrame Q)
          rw [show frame (cubeChart h Q) x = fun i => h • cubeFrame Q i from funext (frame_cubeChart h Q x)]
          simpa [smul_eq_mul] using hm
        · simp [θ,hx]
      rw [he,MeasureTheory.integral_indicator hs,MeasureTheory.integral_const_mul,MeasureTheory.integral_const_mul]
    · simp [hn]

theorem chainCurrent_integerRectifiable {d k} (h : ℝ) (A : Chain d k ℤ) :
    integerRectifiable (chainCurrent h (castInt A)) := by
  induction A using Finsupp.induction_linear with
  | zero =>
    simp only [map_zero,chainCurrent_zero]
    refine ⟨0,0,fun _ => ⟨0,LipschitzWith.const _⟩,?_,?_,?_,?_⟩ <;> simp
  | single Q a => simpa [castInt] using cubeCurrent_integerRectifiable h Q a
  | add X Y hx hy =>
    rw [map_add,chainCurrent_add]
    exact integerRectifiable_add hx hy

theorem chainCurrent_integral {d k} {h : ℝ} (hh : 0 ≤ h) (A : Chain d k ℤ) :
    integral (chainCurrent h (castInt A)) := by
  have hn := chainCurrent_normal hh (castInt A)
  have hr := chainCurrent_integerRectifiable h A
  cases k with
  | zero => exact ⟨hn,hr⟩
  | succ k =>
    refine ⟨hn,hr,?_⟩
    rw [chainCurrent_stokes,castInt,boundary_mapCoeff]
    exact chainCurrent_integerRectifiable h (boundary A)

end FIFN.Euclidean
