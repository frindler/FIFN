module

public import FIFN.Proofs.Young.Extension

/-! # A lattice graph through many corners in every stopping ball

Project the corners on the extended graph back to the selected sites.
This counts distinct corners even when several faces share a base.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

variable {d p k : ℕ}

/-- Membership in the graph over the coordinates indexed by J. -/
def OnGraph (J : Fin p ↪o Fin d) (g : (Fin p → ℤ) → Height J) (z : Fin d → ℤ) : Prop :=
  (fun a : {a // a ∉ axes J} => z a) = g (fun i => z (J i))

/-- The part of the finite corner set in both the ball and the graph. -/
def graphPatch (S : Finset (Fin d → ℤ)) (x : Fin d → ℤ) (r : ℕ)
    (J : Fin p ↪o Fin d) (g : (Fin p → ℤ) → Height J) :=
  (S.filter (nearVertex x r)).filter (OnGraph J g)

/-- Every selected site is the projection of a corner in the patch. -/
theorem LipschitzSelection.card_le_graphPatch {J : Fin p ↪o Fin d}
    {g : (Fin p → ℤ) → Height J} {V : Chain d p (ZMod 2)}
    {x : Fin d → ℤ} {r L : ℕ} {U S}
    (hg : LipschitzSelection J (inBall x r V) U L g)
    (hs : V.support.image Cube.base ⊆ S) :
    U.card ≤ (graphPatch S x r J g).card := by
  apply Finset.card_le_card_of_surjOn (fun z i => z (J i))
  intro y hy
  obtain ⟨Q,hq,he⟩ := Finset.mem_image.mp (hg.occupied y hy)
  obtain ⟨hv,_,ey⟩ := Finset.mem_filter.mp hq
  rw [inBall, Finsupp.support_filter, Finset.mem_filter, entryRadius_le_iff] at hv
  have hz := hs (Finset.mem_image_of_mem Cube.base hv.1)
  refine ⟨Q.base,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hz,hv.2.1⟩,?_⟩,ey⟩
  exact he.trans (congrArg g ey.symm)

/-- At radii below five a graph through the centre alone suffices. -/
def graphLower (d k : ℕ) : ℝ := min (selectionLower d k) (1 / 4^(k+1))

theorem graphLower_pos (d k : ℕ) : 0 < graphLower d k :=
  lt_min (selectionLower_pos d k) (by positivity)

/-- The local graph estimate (G). The constants are independent of the
centre, radius, stopping box and cycles. The graph may depend on all of them. -/
theorem Stop.graph_estimate {A Z : Chain d (k+1) (ZMod 2)} {ε : ℝ}
    {x b : Fin d → ℤ} {R r : ℕ} (hs : Stop A ε b R Z) (ha : boundary A = 0)
    (he : ε ≤ patchThreshold d k) (hx : x ∈ cornerSet A Z) (hr : 1 ≤ r) (hle : r ≤ R) :
    let S := cornerSet A Z
    let B := S.filter (nearVertex x r)
    ∃ (J : Fin (k+1) ↪o Fin d) (g : (Fin (k+1) → ℤ) → Height J),
      GridLipschitz (graphLip d k) g ∧
      graphLower d k * (r:ℝ)^(k+1) ≤ ((graphPatch S x r J g).card : ℝ) ∧
      (graphPatch S x r J g).card ≤ B.card ∧
      (B.card : ℝ) ≤ cornerUpper d k * (r:ℝ)^(k+1) := by
  intro S B
  have upper := hs.corner_upper ha
    (he.trans ((patchThreshold_le d k).trans (stopThreshold_le_one d k))) x hr hle
  by_cases h : 5 ≤ r
  · obtain ⟨J,U,g,hl,hc,hg⟩ := hs.extended_selection ha he hx h hle
    refine ⟨J,g,hl,?_,Finset.card_filter_le ..,upper⟩
    have hn : U.card ≤ (graphPatch S x r J g).card := hg.elim
      (fun t => t.card_le_graphPatch Finset.subset_union_left)
      (fun t => t.card_le_graphPatch Finset.subset_union_right)
    exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
      (hc.trans (Nat.cast_le.mpr hn))
  · -- Any incident face supplies a base direction for the constant graph.
    have hi : x ∈ (A.support ∪ Z.support).image Cube.base := by
      rw [Finset.image_union]
      exact hx
    obtain ⟨Q,_,_⟩ := Finset.mem_image.mp hi
    let g : (Fin (k+1) → ℤ) → Height Q.dir := fun _ a => x a
    refine ⟨Q.dir,g,?_,?_,Finset.card_filter_le ..,upper⟩
    · intro y z a
      simp only [g, sub_self, abs_zero]
      positivity
    · have hmem : x ∈ graphPatch S x r Q.dir g :=
        Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hx,fun a => by omega⟩,rfl⟩
      have hr' : (r:ℝ) ≤ 4 := by exact_mod_cast (show r ≤ 4 by omega)
      calc
        _ ≤ (1 / 4^(k+1)) * (4:ℝ)^(k+1) :=
          mul_le_mul (min_le_right _ _) (pow_le_pow_left₀ (by positivity) hr' _) (by positivity)
            (by positivity)
        _ = 1 := one_div_mul_cancel (by positivity)
        _ ≤ _ := Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨x,hmem⟩)

end FIFN.Young
