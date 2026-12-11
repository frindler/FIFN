module

public import FIFN.Proofs.Young.SelectionBound

/-! # Many parallel faces with Lipschitz heights

Fix the grid and make every height choice before comparing any pair.
Only the auxiliary rectangle partition depends on the pair.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

variable {d p : ℕ}

/-- The values of f on U pick occupied faces and satisfy the sup-norm
Lipschitz estimate. Values outside U are unrestricted. -/
structure LipschitzSelection (J : Fin p ↪o Fin d) (V : Chain d p (ZMod 2))
    (U : Finset (Fin p → ℤ)) (L : ℕ) (f : (Fin p → ℤ) → Height J) : Prop where
  occupied : ∀ x ∈ U, f x ∈ heights J V x
  bound : ∀ x ∈ U, ∀ y ∈ U, ∀ a, |f x a - f y a| ≤ ((L * gridDist x y : ℕ) : ℤ)

theorem LipschitzSelection.mono {J : Fin p ↪o Fin d} {V W : Chain d p (ZMod 2)}
    {U L f} (hf : LipschitzSelection J V U L f) (h : V.support ⊆ W.support) :
    LipschitzSelection J W U L f := by
  refine ⟨fun x hx => ?_, hf.bound⟩
  obtain ⟨Q,hq,eq⟩ := Finset.mem_image.mp (hf.occupied x hx)
  obtain ⟨hv,hd⟩ := Finset.mem_filter.mp hq
  exact Finset.mem_image.mpr ⟨Q,Finset.mem_filter.mpr ⟨h hv,hd⟩,eq⟩

/-- Combine the distance estimate with the width from the gap partition. -/
def selectionLip (d K D : ℕ) : ℕ := (4 * marginDenom d K + 1) * (2*K - 1) * D

variable {k n K D : ℕ} {J : Fin (k+1) ↪o Fin d} {τ : Fin n → Shift d} {w : Fin d → ℤ}
  {T : Chain d (k+1) (ZMod 2)} {S : Finset (Fin (k+1) → ℤ)}

/-- Retain half the good sites, hence at least a quarter of the odd sites.
One history and the same first-child rule work for all retained sites. -/
theorem GoodSites.lipschitz_selection
    (hs : GoodSites J (blockChain τ (axes J) w T) (2^n) K D S) :
    let V := blockChain τ (axes J) w T
    ∃ (σ : Fin (n + extraLevels d K) → Shift d) (U : Finset (Fin (k+1) → ℤ)),
      U ⊆ S ∧ S.card ≤ 2 * U.card ∧ (oddSites J V).card ≤ 4 * U.card ∧
      LipschitzSelection J V U (selectionLip d K D)
        (fun x => firstOddHeight J σ (heights J V x)) := by
  intro V
  obtain ⟨σ,ht,U,sub,hc,hm⟩ := hs.margin_grid
  have top (x) (z) (hz : z ∈ heights J V x) := block_top_cell ht hz
  have hf (x) (hx : x ∈ U) :=
    firstOddHeight_spec (mem_oddSites_iff_heights.mp (hs.odd (sub hx))) (top x)
  have quarter : (oddSites J V).card ≤ 4 * U.card := by
    have := hs.half
    unfold V
    omega
  refine ⟨σ,U,sub,hc,quarter,fun x hx => (hf x hx).mem,?_⟩
  intro x hx y hy a
  obtain ⟨P,hp⟩ := hs.block_partition (sub hx) (sub hy)
  simpa only [selectionLip, mul_assoc] using
    (hf x hx).distance (hf y hy) hp (marginDenom_pos d K) (hm x hx) (hm y hy) (top x) (top y) a

/-- A positive lower density of selected sites at the requested radius. -/
def selectionLower (d k : ℕ) : ℝ := columnLower d k (patchUpper d k) / 8^(k+1) / 4

theorem selectionLower_pos (d k : ℕ) : 0 < selectionLower d k :=
  div_pos (div_pos (columnLower_pos ..) (by positivity)) (by norm_num)

/-- In each stopping ball of radius at least five, one source cycle
supplies all the parallel faces. Both constants depend only on d and k. -/
theorem Stop.lipschitz_selection {A Z : Chain d (k+1) (ZMod 2)} {ε : ℝ}
    {a b : Fin d → ℤ} {R u : ℕ} (hs : Stop A ε b R Z) (ha : boundary A = 0)
    (he : ε ≤ patchThreshold d k) (hx : a ∈ cornerSet A Z) (hu : 5 ≤ u) (hle : u ≤ R) :
    let C := patchUpper d k
    let L := selectionLip d (heightLimit d k C) (scoreLimit d k C)
    ∃ (J : Fin (k+1) ↪o Fin d) (U : Finset (Fin (k+1) → ℤ))
      (f : (Fin (k+1) → ℤ) → Height J),
      selectionLower d k * (u:ℝ)^(k+1) ≤ (U.card : ℝ) ∧
      (LipschitzSelection J (inBall a u A) U L f ∨ LipschitzSelection J (inBall a u Z) U L f) := by
  intro C L
  obtain ⟨r,n,T,J,τ,w,S,_,hr,ht,_,hv,hg⟩ := hs.good_sites ha he hx hu hle
  obtain ⟨σ,U,_,_,hc,hf⟩ := hg.lipschitz_selection
  have sub := block_subset τ (axes J) w T
  refine ⟨J,U,_,?_,ht.imp (fun h => hf.mono (sub.trans h)) (fun h => hf.mono (sub.trans h))⟩
  have hu' : (u:ℝ) / 8 ≤ r := (div_le_iff₀' (by norm_num)).mpr (by exact_mod_cast hr)
  have bound := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu' (k+1))
    (columnLower_pos d k C).le).trans (hv.many.trans (Nat.cast_le.mpr hc))
  rw [selectionLower, div_mul_eq_mul_div, div_le_iff₀ (by norm_num),
    div_mul_eq_mul_div, mul_div_assoc, ← div_pow, mul_comm (U.card:ℝ)]
  exact_mod_cast bound

end FIFN.Young
