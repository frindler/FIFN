module

public import FIFN.Proofs.Young.Groups

/-! # Transverse coordinates of a lattice graph

While moving towards the graph we only need to track the base and the
transverse coordinates still to be moved. This keeps the cost of the
homotopy linear in the initial distance.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

/-- A bound on individual terms is enough, and need only hold on the
support of the input. This allows the constant to depend on its location. -/
theorem l1_map_le_of_support {α β : Type*} {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    (P : (α →₀ E) →+ (β →₀ F)) (T : α →₀ E) (C : ℝ)
    (h : ∀ Q ∈ T.support, l1 (P (Finsupp.single Q (T Q))) ≤ C * ‖T Q‖) :
    l1 (P T) ≤ C * l1 T := by
  have eq : P T = ∑ Q ∈ T.support, P (Finsupp.single Q (T Q)) := by
    rw [← map_sum]
    exact congrArg P T.sum_single.symm
  rw [eq]
  apply (l1_sum_le _ _).trans
  simpa only [l1, Finsupp.sum, Finset.mul_sum] using Finset.sum_le_sum h

namespace LatticeGraph

variable {d k : ℕ} (g : LatticeGraph d k)

abbrev Normal := {a // a ∉ axes g.dir}

/-- Fix the same order in every degree and for every coefficient group. -/
def order : List g.Normal := (Finset.univ : Finset g.Normal).toList

theorem order_nodup : g.order.Nodup := Finset.nodup_toList _

theorem mem_order (a : g.Normal) : a ∈ g.order := by simp [order]

theorem order_length : g.order.length ≤ d := by
  simp [order]

/-- Extend the target for one coordinate constantly along all transverse axes. -/
def targetHeight (a : g.Normal) (v : Fin d → ℤ) : ℤ :=
  g.height (fun j => v (g.dir j)) a

theorem target_shift (a c : g.Normal) (v : Fin d → ℤ) (n : ℤ) :
    g.targetHeight a (shiftVertex v c n) = g.targetHeight a v := by
  have e (j) : c.val ≠ g.dir j := fun h => c.property (h ▸ mem_axes g.dir j)
  simp [targetHeight, shiftVertex, e]

theorem target_le (a : g.Normal) (v w : Fin d → ℤ) :
    |g.targetHeight a v - g.targetHeight a w| ≤ (graphLip d k : ℤ) * gridDist v w := by
  have h : gridDist (fun j => v (g.dir j)) (fun j => w (g.dir j)) ≤ gridDist v w :=
    gridDist_le_iff.mpr (mem_latticeBox.mpr fun j =>
      mem_latticeBox.mp (gridDist_le_iff.mp le_rfl) (g.dir j))
  apply (g.bound _ _ a).trans
  exact_mod_cast Nat.mul_le_mul_left (graphLip d k) h

/-- Distance control only in the coordinates still used by the sweep. -/
structure Near (s : List g.Normal) (z : Fin d → ℤ) (r : ℕ) (v : Fin d → ℤ) : Prop where
  base : ∀ j, |v (g.dir j) - z (g.dir j)| ≤ (r : ℤ)
  rest : ∀ a ∈ s, |v a.val - z a.val| ≤ (r : ℤ)

variable {g} {s : List g.Normal} {v z : Fin d → ℤ} {r : ℕ}

theorem Near.of_dist (h : gridDist v z ≤ r) : g.Near s z r v := by
  have hx := mem_latticeBox.mp (gridDist_le_iff.mp h)
  have ha (a) : |v a - z a| ≤ (r:ℤ) := by
    have := hx a
    rw [abs_le]
    omega
  exact ⟨fun j => ha _, fun a _ => ha _⟩

theorem Near.gap (h : g.Near s z r v) (hz : OnGraph g.dir g.height z)
    {a : g.Normal} (ha : a ∈ s) :
    |(v a : ℝ) - g.targetHeight a v| ≤ (1 + (graphLip d k : ℝ)) * r := by
  have hb : gridDist (fun j => v (g.dir j)) (fun j => z (g.dir j)) ≤ r := by
    apply gridDist_le_iff.mpr
    apply mem_latticeBox.mpr
    intro j
    have := abs_le.mp (h.base j)
    omega
  have hl := (g.bound (fun j => v (g.dir j)) (fun j => z (g.dir j)) a).trans
    (Int.ofNat_le.mpr (Nat.mul_le_mul_left (graphLip d k) hb))
  have he : z a = g.targetHeight a z := congrFun hz a
  have h1 := abs_le.mp (h.rest a ha)
  have h2 := abs_le.mp hl
  unfold targetHeight at *
  push_cast at h2
  have hh : |v a - g.height (fun j => v (g.dir j)) a| ≤
      (1 + (graphLip d k : ℤ)) * r := by
    rw [abs_le, add_mul, one_mul]
    omega
  exact_mod_cast hh

theorem Near.tail {a : g.Normal} {w : Fin d → ℤ}
    (h : g.Near (a :: s) z r v) (hn : (a :: s).Nodup)
    (step : ∀ c, c ≠ a.val → v c ≤ w c ∧ w c ≤ v c + 1) :
    g.Near s z (r+1) w := by
  have le (c) (hc : c ≠ a.val) (hb : |v c - z c| ≤ (r:ℤ)) :
      |w c - z c| ≤ ((r+1:ℕ):ℤ) := by
    have := step c hc
    rw [abs_le] at hb ⊢
    omega
  refine ⟨fun j => le _ (fun e => a.property (e ▸ mem_axes g.dir j)) (h.base j), ?_⟩
  intro c hc
  apply le _ _ (h.rest c (List.mem_cons_of_mem _ hc))
  intro e
  exact (List.nodup_cons.mp hn).1 (Subtype.ext e ▸ hc)

end LatticeGraph
end FIFN.Young
