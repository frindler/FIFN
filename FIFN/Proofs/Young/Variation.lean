module

public import FIFN.Proofs.Young.Incidence

/-! # Shared thresholds and total variation

A nonparallel cube with a base facet determines the missing axis and the
site. Each occupied cube thus pays at most once, as does each boundary
defect. The bound holds over any finite collection of base facets.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

variable {d k : ℕ}

variable {ι : Type} [Fintype ι]

/-- First integer enlargement of the coordinate intervals containing `z`. -/
def rectEntry (lo hi z : ι → ℤ) : ℕ :=
  Finset.univ.sup fun a => max (lo a - z a).toNat (z a - hi a).toNat

theorem rectEntry_le_iff (lo hi z : ι → ℤ) (t : ℕ) :
    rectEntry lo hi z ≤ t ↔ ∀ a, lo a - t ≤ z a ∧ z a ≤ hi a + t := by
  simp only [rectEntry, Finset.sup_le_iff, Finset.mem_univ, true_implies, max_le_iff,
    Int.toNat_le]
  exact forall_congr' fun _ => by omega

/-- Neighbouring heights enter at most one threshold apart. -/
theorem rectEntry_adjacent (lo hi : ι → ℤ) {z z' : ι → ℤ}
    (h : ∀ a, z a - z' a ≤ 1 ∧ z' a - z a ≤ 1) :
    ParityCuts.adjacentTimes (rectEntry lo hi z, rectEntry lo hi z') := by
  constructor <;> apply (rectEntry_le_iff ..).mpr <;> intro a
  all_goals
    have hz := (rectEntry_le_iff lo hi z _).mp le_rfl a
    have hz' := (rectEntry_le_iff lo hi z' _).mp le_rfl a
    have := h a
    omega

/-- Count objects over fibres when their images determine both the
fibre and the object within it. -/
private theorem sum_fibres_le {α β γ : Type*} (S : Finset α) (f : α → Finset β)
    (g : β → γ) (T : Finset γ)
    (maps : ∀ a b, b ∈ f a → g b ∈ T)
    (unique : ∀ a b a' b', b ∈ f a → b' ∈ f a' → g b = g b' → a = a' ∧ b = b') :
    ∑ a ∈ S, (f a).card ≤ T.card := by
  rw [← Finset.card_sigma]
  apply Finset.card_le_card_of_injOn (fun z => g z.2)
  · intro z hz
    exact maps _ _ (Finset.mem_sigma.mp hz).2
  · rintro ⟨a,b⟩ hz ⟨a',b'⟩ hz' he
    obtain ⟨rfl,rfl⟩ := unique a b a' b' (Finset.mem_sigma.mp hz).2
      (Finset.mem_sigma.mp hz').2 he
    rfl

/-- The same global variation bound works for every finite set of facets,
independently of the height test and the number of thresholds up to h. -/
theorem sum_facetCost_le (J : Fin (k+1) ↪o Fin d) (V : Chain d (k+1) (ZMod 2))
    (h : ℕ) (S : Finset (Fin (k+1) × (Fin (k+1) → ℤ))) :
    ∑ f ∈ S, facetCost J f.1 f.2 V h ≤ V.support.card + (boundary V).support.card * h := by
  simp only [facetCost, Finset.sum_add_distrib, ← Finset.sum_mul]
  apply Nat.add_le_add
  · apply sum_fibres_le S _ Prod.fst
    · exact fun _ _ he => (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
    · rintro ⟨i,y⟩ ⟨Q,j⟩ ⟨i',y'⟩ ⟨Q',j'⟩ he he' (rfl : Q = Q')
      obtain ⟨_,hne,hj,hy⟩ := Finset.mem_filter.mp he
      obtain ⟨_,_,hj',hy'⟩ := Finset.mem_filter.mp he'
      have hjj : j = j' := transverse_unique hj hj' hne
      subst j'
      exact ⟨Prod.ext (dropAxis_injective J (hj.symm.trans hj')) (hy.symm.trans hy'), rfl⟩
  · apply Nat.mul_le_mul_right
    apply sum_fibres_le S _ id
    · exact fun _ _ he => (Finset.mem_filter.mp he).1
    · rintro a F b G he he' (rfl : F = G)
      obtain ⟨_,hi,hy⟩ := Finset.mem_filter.mp he
      obtain ⟨_,hi',hy'⟩ := Finset.mem_filter.mp he'
      exact ⟨Prod.ext (dropAxis_injective J (hi.symm.trans hi')) (hy.symm.trans hy'), rfl⟩

/-- One finite set contains the support of all the costs, for every h. -/
theorem facetCost_finite (J : Fin (k+1) ↪o Fin d) (V : Chain d (k+1) (ZMod 2)) :
    ∃ S : Finset (Fin (k+1) × (Fin (k+1) → ℤ)), ∀ i y, (i,y) ∉ S →
      ∀ h, facetCost J i y V h = 0 := by
  refine ⟨Finset.univ ×ˢ (V.support.image (site J) ∪ (boundary V).support.image (site J)), ?_⟩
  intro i y hn h
  simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_union, not_or] at hn
  have he : transverseFaces J i y V = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨hm,_,_,hy⟩ := Finset.mem_filter.mp he
    exact hn.1 (Finset.mem_image.mpr ⟨_,(Finset.mem_product.mp hm).1,hy⟩)
  have hd : defects J i y V = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro F hf
    obtain ⟨hm,_,hy⟩ := Finset.mem_filter.mp hf
    exact hn.2 (Finset.mem_image.mpr ⟨_,hm,hy⟩)
  simp [facetCost,he,hd]

/-- The total budget of an extracted block has the same order as its mass
bound, including the contribution of the boundary at mesh h. -/
theorem ManyColumns.sum_cost {J : Fin (k+1) ↪o Fin d} {V : Chain d (k+1) (ZMod 2)}
    {r h : ℕ} {C : ℝ} (hv : ManyColumns J V r C) (hh : h ≤ r)
    (S : Finset (Fin (k+1) × (Fin (k+1) → ℤ))) :
    (∑ f ∈ S, (facetCost J f.1 f.2 V h : ℝ)) ≤ (C + columnBoundary d k C) * (r:ℝ)^(k+1) := by
  have hs := (Nat.cast_le (α := ℝ)).mpr (sum_facetCost_le J V h S)
  push_cast at hs
  apply hs.trans
  rw [add_mul, pow_succ, ← mul_assoc (columnBoundary d k C)]
  exact add_le_add (by simpa only [pow_succ] using hv.mass_le)
    (mul_le_mul hv.boundary_le (Nat.cast_le.mpr hh) (by positivity)
      ((Nat.cast_nonneg _).trans hv.boundary_le))

variable (J : Fin (k+1) ↪o Fin d) (i : Fin (k+1)) (y : Fin (k+1) → ℤ)
  (V : Chain d (k+1) (ZMod 2))

/-- For any common entry time changing by at most one across transverse
edges, the same facet cost bounds the number of disagreeing thresholds. -/
theorem column_discrepancy (entry : Height J → ℕ)
    (unit : ∀ e ∈ transverseFaces J i y V,
      ParityCuts.adjacentTimes (entry (endpoints J e).1, entry (endpoints J e).2)) (h : ℕ) :
    ParityCuts.score (fun t =>
      xor (ParityCuts.column entry (heights J V (prevSite y i)).toList t)
        (ParityCuts.column entry (heights J V y).toList t)) h ≤ facetCost J i y V h := by
  have hu : ∀ e ∈ facetEdges J i y V, ParityCuts.adjacentTimes (entry e.1, entry e.2) := by
    intro e he
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp he
    exact unit q (Finset.mem_toList.mp hq)
  simpa only [facetEdges, facetDefects, List.length_map, Finset.length_toList, facetCost] using
    ParityCuts.discrepancy_of_incidence _ _ _ _ (column_incidence J i y V) entry hu h

/-- Parity in the common t-step enlargement of the rectangle [lo, hi]. -/
def rectParity (lo hi : Height J) (t : ℕ) : Bool :=
  ParityCuts.column (rectEntry lo hi) (heights J V y).toList t

theorem rectParity_iff (lo hi : Height J) (t : ℕ) :
    rectParity J y V lo hi t = true ↔
      Odd ((heights J V y).filter fun z => ∀ a, lo a - t ≤ z a ∧ z a ≤ hi a + t).card := by
  simp only [rectParity, ParityCuts.column, oddCount_toList_iff, ParityCuts.inside,
    decide_eq_true_eq, rectEntry_le_iff]

theorem rect_discrepancy (lo hi : Height J) (h : ℕ) :
    ParityCuts.score (fun t => xor (rectParity J (prevSite y i) V lo hi t)
      (rectParity J y V lo hi t)) h ≤ facetCost J i y V h :=
  column_discrepancy J i y V (rectEntry lo hi)
    (fun e _ => rectEntry_adjacent lo hi (endpoints_near J e)) h

/-- The scalar function used for selection, with the same rectangle and
the same initial segment of thresholds at every base site. -/
def rectScore (lo hi : Height J) (n : ℕ) : ℕ :=
  ParityCuts.score (rectParity J y V lo hi) n

/-- A single summable cost controls all rectangles and all n ≤ h. -/
theorem rectScore_bound (lo hi : Height J) {n h : ℕ} (hn : n ≤ h) :
    rectScore J (prevSite y i) V lo hi n ≤ rectScore J y V lo hi n + facetCost J i y V h ∧
    rectScore J y V lo hi n ≤ rectScore J (prevSite y i) V lo hi n + facetCost J i y V h :=
  ParityCuts.score_bound _ _ hn (rect_discrepancy J i y V lo hi h)

end FIFN.Young
