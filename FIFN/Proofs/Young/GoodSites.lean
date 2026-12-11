module

public import FIFN.Proofs.Young.Maximal

/-! # Common good sites for all rectangle scores

Add the height count to the incoming facet costs. A single maximal bound
now controls the size of each column (at radius zero) and the oscillation
of every score. The selection is independent of the rectangle and n.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

variable {d k r h : ℕ} {C : ℝ} {J : Fin (k+1) ↪o Fin d}
  {V : Chain d (k+1) (ZMod 2)} {x y : Fin (k+1) → ℤ}

/-- Count each facet at the site on its positive side. -/
def siteCost (J : Fin (k+1) ↪o Fin d) (V : Chain d (k+1) (ZMod 2))
    (h : ℕ) (y : Fin (k+1) → ℤ) : ℝ :=
  (heights J V y).card + ∑ i, (facetCost J i y V h : ℝ)

theorem siteCost_nonneg (J : Fin (k+1) ↪o Fin d) (V : Chain d (k+1) (ZMod 2))
    (h : ℕ) (y : Fin (k+1) → ℤ) : 0 ≤ siteCost J V h y := by
  unfold siteCost
  positivity

/-- Distinct columns charge disjoint subsets of the original support. -/
theorem sum_heights_le (J : Fin (k+1) ↪o Fin d) (V : Chain d (k+1) (ZMod 2))
    (S : Finset (Fin (k+1) → ℤ)) :
    ∑ y ∈ S, (heights J V y).card ≤ V.support.card := by
  simp only [card_heights, column]
  calc
    _ ≤ ∑ y ∈ S, (V.support.filter fun Q => site J Q = y).card := by
      apply Finset.sum_le_sum
      intro y _
      exact Finset.card_le_card (Finset.monotone_filter_right _ (fun _ _ h => h.2))
    _ ≤ _ := by
      rw [Finset.sum_card_fiberwise_eq_card_filter]
      exact Finset.card_filter_le _ _

theorem ManyColumns.sum_siteCost (hv : ManyColumns J V r C) (hh : h ≤ r)
    (S : Finset (Fin (k+1) → ℤ)) :
    ∑ y ∈ S, siteCost J V h y ≤ (2*C + columnBoundary d k C) * (r:ℝ)^(k+1) := by
  have hm := (Nat.cast_le (α := ℝ)).mpr (sum_heights_le J V S)
  rw [Nat.cast_sum] at hm
  have hf := hv.sum_cost hh (Finset.univ ×ˢ S)
  rw [Finset.sum_product, Finset.sum_comm] at hf
  unfold siteCost
  rw [Finset.sum_add_distrib]
  exact (add_le_add (hm.trans hv.mass_le) hf).trans_eq (by ring)

/-- A single positive integer serves as both the maximal threshold and
the column size bound. The factor two reserves half of the odd sites. -/
def heightLimit (d k : ℕ) (C : ℝ) : ℕ :=
  ⌈2 * 2^(k+1) * (2*C + columnBoundary d k C) / columnLower d k C⌉₊ + 1

theorem heightLimit_pos (d k : ℕ) (C : ℝ) : 0 < heightLimit d k C := Nat.succ_pos _

/-- At least half of the odd sites pass every centred average test. -/
theorem ManyColumns.half_good (hv : ManyColumns J V r C) (hh : h ≤ r) :
    (oddSites J V).card ≤
      2 * ((oddSites J V).filter (atMost (siteCost J V h) (heightLimit d k C))).card := by
  let L := heightLimit d k C
  let P := atMost (siteCost J V h) (L:ℝ)
  have hl : 0 < (L:ℝ) := Nat.cast_pos.mpr (heightLimit_pos d k C)
  have hc : 2 * (2:ℝ)^(k+1) * (2*C + columnBoundary d k C) ≤ L * columnLower d k C := by
    apply (div_le_iff₀ (columnLower_pos d k C)).mp
    exact (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
  have hw := weak_maximal _ (siteCost_nonneg J V h) (hv.sum_siteCost hh) hl (oddSites J V)
  have hbad : 2 * ((oddSites J V).filter fun y => ¬ P y).card ≤ (oddSites J V).card := by
    apply (Nat.cast_le (α := ℝ)).mp
    apply le_of_mul_le_mul_left _ hl
    push_cast
    have h₁ := mul_le_mul_of_nonneg_right hc (show 0 ≤ (r:ℝ)^(k+1) by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hv.many hl.le
    unfold P
    linarith only [hw,h₁,h₂]
  have he := (oddSites J V).card_filter_add_card_filter_not P
  change (oddSites J V).card ≤ 2 * ((oddSites J V).filter P).card
  omega

/-- The local estimate with the common weight, in the form used by
the lattice Poincaré inequality. -/
theorem rectScore_step (J : Fin (k+1) ↪o Fin d) (V : Chain d (k+1) (ZMod 2))
    (lo hi : Height J) {n : ℕ} (hn : n ≤ h) (y : Fin (k+1) → ℤ) (i : Fin (k+1)) :
    |(rectScore J (prevSite y i) V lo hi n : ℝ) - rectScore J y V lo hi n| ≤ siteCost J V h y := by
  obtain ⟨ha,hb⟩ := rectScore_bound J i y V lo hi hn
  have ha' := (Nat.cast_le (α := ℝ)).mpr ha
  have hb' := (Nat.cast_le (α := ℝ)).mpr hb
  push_cast at ha' hb'
  have hc : (facetCost J i y V h : ℝ) ≤ siteCost J V h y :=
    le_add_of_nonneg_of_le (by positivity)
      (Finset.single_le_sum (fun j _ => Nat.cast_nonneg (facetCost J j y V h)) (Finset.mem_univ i))
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Round the two-point bound up to a positive integer for later gap tests. -/
def scoreLimit (d k : ℕ) (C : ℝ) : ℕ :=
  ⌈maximalFactor k * ((heightLimit d k C : ℝ) + heightLimit d k C)⌉₊ + 1

theorem scoreLimit_pos (d k : ℕ) (C : ℝ) : 0 < scoreLimit d k C := Nat.succ_pos _

/-- A common selection. Both score inequalities are stated over the
naturals so they can be fed directly to the shared parity tests. -/
structure GoodSites (J : Fin (k+1) ↪o Fin d) (V : Chain d (k+1) (ZMod 2))
    (h K D : ℕ) (S : Finset (Fin (k+1) → ℤ)) : Prop where
  odd : S ⊆ oddSites J V
  half : (oddSites J V).card ≤ 2 * S.card
  few : ∀ y ∈ S, (heights J V y).card ≤ K
  scores : ∀ x ∈ S, ∀ y ∈ S, ∀ lo hi : Height J, ∀ n ≤ h,
    rectScore J x V lo hi n ≤ rectScore J y V lo hi n + D * gridDist x y ∧
    rectScore J y V lo hi n ≤ rectScore J x V lo hi n + D * gridDist x y

/-- One set of at least half the odd sites works for every rectangle,
including singletons, and every number of thresholds up to the mesh. -/
theorem ManyColumns.good_sites (hv : ManyColumns J V r C) (hh : h ≤ r) :
    ∃ S, GoodSites J V h (heightLimit d k C) (scoreLimit d k C) S := by
  let L := heightLimit d k C
  let P := atMost (siteCost J V h) (L:ℝ)
  refine ⟨(oddSites J V).filter P, Finset.filter_subset _ _, hv.half_good hh, ?_, ?_⟩
  · intro y hy
    have hy' : P y := (Finset.mem_filter.mp hy).2
    exact Nat.cast_le.mp ((le_add_of_nonneg_right (by positivity)).trans (atMost.point hy'))
  · intro x hx y hy lo hi n hn
    have hx' : P x := (Finset.mem_filter.mp hx).2
    have hy' : P y := (Finset.mem_filter.mp hy).2
    have hb := maximal_difference (fun z => (rectScore J z V lo hi n : ℝ)) _
      (siteCost_nonneg J V h) (rectScore_step J V lo hi hn) hx' hy'
    have hd : maximalFactor k * ((L:ℝ)+L) ≤ (scoreLimit d k C : ℝ) :=
      (Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_succ _))
    obtain ⟨ha,hb⟩ := abs_sub_le_iff.mp (hb.trans (mul_le_mul_of_nonneg_right hd (by positivity)))
    rw [sub_le_iff_le_add'] at ha hb
    exact_mod_cast And.intro ha hb

variable {S : Finset (Fin (k+1) → ℤ)} {K D : ℕ}

theorem GoodSites.many (hs : GoodSites J V h K D S) (hv : ManyColumns J V r C) :
    columnLower d k C / 2 * (r:ℝ)^(k+1) ≤ (S.card : ℝ) := by
  have hh : ((oddSites J V).card : ℝ) ≤ 2 * S.card := by exact_mod_cast hs.half
  linarith only [hv.many,hh]

/-- If neither column acquires a new height during the first b enlargements,
a score difference of at most b forces equal initial parities. -/
theorem GoodSites.isolated (hs : GoodSites J V h K D S) (hx : x ∈ S) (hy : y ∈ S)
    (lo hi : Height J) (hb : D * gridDist x y < h)
    (gap : ∀ z ∈ heights J V x ∪ heights J V y,
      rectEntry lo hi z = 0 ∨ D * gridDist x y < rectEntry lo hi z) :
    rectParity J x V lo hi 0 = rectParity J y V lo hi 0 := by
  obtain ⟨ha,hb'⟩ := hs.scores x hx y hy lo hi _ (Nat.succ_le_of_lt hb)
  exact ParityCuts.isolated_parity (rectEntry lo hi) _ _ _
    (fun z hz => gap z (by simpa using hz)) ha hb'

/-- In every stopping ball at a relevant scale, retain the original block
and mesh together with the common selection. Both integer bounds depend
only on the dimensions. -/
theorem Stop.good_sites {A Z : Chain d (k+1) (ZMod 2)} {ε : ℝ}
    {a b : Fin d → ℤ} {R u : ℕ} (hs : Stop A ε b R Z) (ha : boundary A = 0)
    (he : ε ≤ patchThreshold d k) (hx : a ∈ cornerSet A Z) (hu : 5 ≤ u) (hle : u ≤ R) :
    ∃ (r n : ℕ) (T : Chain d (k+1) (ZMod 2)) (J : Fin (k+1) ↪o Fin d)
      (σ : Fin n → Shift d) (w : Fin d → ℤ) (S : Finset (Fin (k+1) → ℤ)),
      4*r < u ∧ u ≤ 8*r ∧
      (T.support ⊆ (inBall a u A).support ∨ T.support ⊆ (inBall a u Z).support) ∧
      SurvivingPatch T r n (patchUpper d k) ∧
      ManyColumns J (blockChain σ (axes J) w T) r (patchUpper d k) ∧
      GoodSites J (blockChain σ (axes J) w T) (2^n)
        (heightLimit d k (patchUpper d k)) (scoreLimit d k (patchUpper d k)) S := by
  obtain ⟨r,n,T,J,σ,w,hr,hr',ht,hp,_,hv⟩ := hs.odd_block ha he hx hu hle
  obtain ⟨S,hS⟩ := hv.good_sites hp.mesh_le
  exact ⟨r,n,T,J,σ,w,S,hr,hr',ht,hp,hv,hS⟩

end FIFN.Young
