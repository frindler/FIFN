module

public import FIFN.Proofs.Young.GraphMap

/-! # Mass of the graph map and its homotopy

A reset has bounded mass regardless of the starting height. The strip
removed in doing so has mass linear in the distance to a graph point.
The remaining coordinates move at most one unit during a reset.
-/

@[expose] public section
noncomputable section
namespace FIFN.Young.LatticeGraph

variable {d k p : ℕ} (g : LatticeGraph d k) {E : Type*} [NormedAddCommGroup E]

def resetFactor (d k p : ℕ) : ℝ := 1 + 2 * p * (graphLip d k : ℝ)

def sweepFactor (d k p : ℕ) : ℝ := 1 + graphLip d k + 2 * resetFactor d k p

theorem one_le_resetFactor (d k p : ℕ) : 1 ≤ resetFactor d k p :=
  le_add_of_nonneg_right (by positivity)

theorem one_le_sweepFactor (d k p : ℕ) : 1 ≤ sweepFactor d k p := by
  unfold sweepFactor resetFactor
  exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))

private theorem l1_reset (a : g.Normal) (T : Chain d p E) :
    l1 (reset a (g.targetHeight a) T) ≤ resetFactor d k p * l1 T :=
  l1_map_le_of_support _ _ _ fun Q _ =>
    l1_reset_single a.val (g.targetHeight a) (g.target_shift a a) (g.target_le a) Q _

private theorem l1_pushAlong (s : List g.Normal) (T : Chain d p E) :
    l1 (g.pushAlong s T) ≤ resetFactor d k p ^ s.length * l1 T := by
  induction s generalizing T with
  | nil => simp [pushAlong]
  | cons a s ih =>
    rw [pushAlong, AddMonoidHom.comp_apply, List.length_cons, pow_succ, mul_assoc]
    exact (ih _).trans (mul_le_mul_of_nonneg_left (g.l1_reset a T)
      (pow_nonneg (zero_le_one.trans (one_le_resetFactor ..)) _))

/-- Uniform control of the ambient push, also on nonparallel chains. -/
theorem l1_graphMap_project (T : Chain d p E) :
    l1 (g.graphMap (baseProject g.dir T)) ≤ resetFactor d k p ^ d * l1 T := by
  rw [graphMap_project]
  exact (g.l1_pushAlong _ T).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (one_le_resetFactor ..) g.order_length)
    (Finset.sum_nonneg fun _ _ => norm_nonneg _))

theorem l1_graphMap (T : Chain (k+1) p E) :
    l1 (g.graphMap T) ≤ resetFactor d k p ^ d * l1 T := by
  apply l1_map_le_of_support
  intro Q _
  have h := g.l1_graphMap_project (baseInclude g.dir (Finsupp.single Q (T Q)))
  rw [baseProject_include, baseInclude_single, l1_single] at h
  exact h

/-- One strip plus the remaining sweeps. Increasing the radius by one
costs at most a factor of two in the linear weight. -/
private theorem sweep_step {A B L r x : ℝ} (ha : 1 ≤ A) (hb : 0 ≤ B)
    (hl : 0 ≤ L) (hr : 0 ≤ r) (hx : 0 ≤ x) :
    L * r * x + A * (r + 1 + 1) * (B * x) ≤
      A * (L + 2 * B) * (r + 1) * x := by
  have h1 : L * r * x ≤ A * L * (r+1) * x := by
    gcongr
    · exact le_mul_of_one_le_left hl ha
    · linarith
  have h2 : r+1+1 ≤ 2*(r+1) := by linarith
  calc
    _ ≤ A * L * (r+1) * x + A * (2*(r+1)) * (B*x) :=
      add_le_add h1 (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left h2 (zero_le_one.trans ha)) (mul_nonneg hb hx))
    _ = _ := by ring

private theorem l1_sweepAlong (s : List g.Normal) (hn : s.Nodup)
    {z : Fin d → ℤ} (hz : OnGraph g.dir g.height z) {r : ℕ}
    (Q : Cube d p) (x : E) (hq : g.Near s z r Q.base) :
    l1 (g.sweepAlong s (Finsupp.single Q x)) ≤
      sweepFactor d k p ^ s.length * ((r:ℝ)+1) * ‖x‖ := by
  induction s generalizing r Q x with
  | nil => simp only [sweepAlong, AddMonoidHom.zero_apply, l1_zero, List.length_nil, pow_zero]
           positivity
  | cons a s ih =>
    let T := reset a (g.targetHeight a) (Finsupp.single Q x)
    have tail : l1 (g.sweepAlong s T) ≤
        sweepFactor d k p ^ s.length * ((r:ℝ)+1+1) * l1 T := by
      apply l1_map_le_of_support
      intro P hp
      have near := hq.tail hn (reset_near a.val (g.targetHeight a) (g.target_shift a a)
        (Q := Q) (x := x) (P := P) hp)
      simpa only [Nat.cast_add,Nat.cast_one] using ih (List.nodup_cons.mp hn).2 P (T P) near
    have mass : l1 T ≤ resetFactor d k p * ‖x‖ := by
      simpa only [l1_single] using g.l1_reset a (Finsupp.single Q x)
    have ha := one_le_pow₀ (n := s.length) (one_le_sweepFactor d k p)
    have ha' := zero_le_one.trans ha
    rw [sweepAlong, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, List.length_cons, pow_succ]
    apply (l1_add_le _ _).trans
    apply (add_le_add ((l1_vertical_single _ _ _ _).trans
      (mul_le_mul_of_nonneg_right (hq.gap hz List.mem_cons_self) (norm_nonneg x)))
      (tail.trans (mul_le_mul_of_nonneg_left mass (by positivity)))).trans
    exact sweep_step ha (zero_le_one.trans (one_le_resetFactor ..)) (by positivity)
      (by positivity) (norm_nonneg x)

/-- Any graph point can witness the distance bound. No nearest point
or choice of graph point enters the definition of the homotopy. -/
theorem l1_graphHomotopy_single (Q : Cube d p) (x : E) {z : Fin d → ℤ}
    (hz : OnGraph g.dir g.height z) {r : ℕ} (hr : gridDist Q.base z ≤ r) :
    l1 (g.graphHomotopy (Finsupp.single Q x)) ≤
      sweepFactor d k p ^ d * ((r:ℝ)+1) * ‖x‖ := by
  apply (g.l1_sweepAlong _ g.order_nodup hz Q x (Near.of_dist hr)).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (one_le_sweepFactor ..) g.order_length) (by positivity)) (norm_nonneg x)

/-- The graph point may vary from face to face. -/
theorem l1_graphHomotopy (T : Chain d p E) {r : ℕ}
    (h : ∀ Q ∈ T.support, ∃ z, OnGraph g.dir g.height z ∧ gridDist Q.base z ≤ r) :
    l1 (g.graphHomotopy T) ≤ sweepFactor d k p ^ d * ((r:ℝ)+1) * l1 T := by
  apply l1_map_le_of_support
  intro Q hq
  obtain ⟨z,hz,hr⟩ := h Q hq
  exact g.l1_graphHomotopy_single Q _ hz hr

end FIFN.Young.LatticeGraph
