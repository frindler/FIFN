module

public import FIFN.Proofs.Young.UpperDensity

/-! # A patch with substantial mean surviving mass

The local comparison gives a lower bound on *every* competitor for the
boundary of the slice. Averaging the prism competitors therefore gives
a lower bound on the mean coarse mass over all histories. This is the
quantity needed when we subsequently fix only the transverse shifts.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

variable {d k : ℕ} {A D : Chain d (k+1) (ZMod 2)} {Q : Cube d (k+1)}
  {ε C : ℝ} {r n : ℕ}

/-- Reserve half the lower density bound for the cost of any competitor. -/
def patchThreshold (d k : ℕ) : ℝ :=
  min (stopThreshold d k) (densityConstant d k / (2 * 4^(k+1)))

theorem patchThreshold_pos (d k : ℕ) : 0 < patchThreshold d k := by
  have := densityConstant_pos d k
  exact lt_min (stopThreshold_pos d k) (by positivity)

theorem patchThreshold_le (d k : ℕ) : patchThreshold d k ≤ stopThreshold d k :=
  min_le_left _ _

/-- Slicing a ball of mass at most C r^(k+1) costs at most this
constant times r^k. -/
def patchBoundary (k : ℕ) (C : ℝ) : ℝ := 2 * ((k:ℝ)+1) * C

def patchFactor (d k : ℕ) (B : ℝ) : ℝ :=
  2 * max 1 (4 * 2^d * B / densityConstant d k)

theorem patchFactor_pos (d k : ℕ) (B : ℝ) : 0 < patchFactor d k B := by
  unfold patchFactor
  positivity

/-- Round max(1, r/M) down to a power h of two. Then h − 1 ≤ r/M
even when r is smaller than M. -/
theorem exists_patch_mesh (d k : ℕ) {B : ℝ} (hb : 0 ≤ B) {r : ℕ} (hr : 0 < r) :
    ∃ n : ℕ, 2^n ≤ r ∧ (r:ℝ) ≤ patchFactor d k B * (2:ℝ)^n ∧
      (2:ℝ)^d * (2^n - 1) * B ≤ densityConstant d k * (r:ℝ) / 4 := by
  let M := max 1 (4 * (2:ℝ)^d * B / densityConstant d k)
  have hm : 1 ≤ M := le_max_left _ _
  have hp : 0 < M := zero_lt_one.trans_le hm
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨n,hl,hu⟩ := exists_nat_pow_near (le_max_left (1:ℝ) ((r:ℝ)/M)) one_lt_two
  refine ⟨n, ?_, ?_, ?_⟩
  · have h := hl.trans (max_le hr' (div_le_self (by positivity) hm))
    exact_mod_cast h
  · have h := (div_lt_iff₀ hp).mp ((le_max_right _ _).trans_lt hu)
    rw [pow_succ] at h
    change (r:ℝ) ≤ 2 * M * 2^n
    linarith
  · have he : (2:ℝ)^n - 1 ≤ (r:ℝ)/M := by
      rw [sub_le_iff_le_add]
      exact hl.trans (max_le (le_add_of_nonneg_left (by positivity))
        (le_add_of_nonneg_right zero_le_one))
    have hc := (div_le_iff₀ (densityConstant_pos d k)).mp
      (show 4 * (2:ℝ)^d * B / densityConstant d k ≤ M from le_max_right _ _)
    calc
      _ ≤ (2:ℝ)^d * ((r:ℝ)/M) * B :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he (by positivity)) hb
      _ ≤ _ := by
        field_simp
        linarith only [hc]

/-- The estimates for the next column argument. Here r is the inner
radius of the slice, 2^n is the mesh, and C bounds the outer density. -/
structure SurvivingPatch (T : Chain d (k+1) (ZMod 2)) (r n : ℕ) (C : ℝ) : Prop where
  dim : k+1 ≤ d
  positive : 0 < r
  mesh_le : 2^n ≤ r
  radius_le : (r:ℝ) ≤ patchFactor d k (patchBoundary k C) * (2:ℝ)^n
  mass_ge : densityConstant d k * (r:ℝ)^(k+1) ≤ (T.support.card : ℝ)
  mass_le : (T.support.card : ℝ) ≤ C * (r:ℝ)^(k+1)
  boundary_le : ((boundary T).support.card : ℝ) ≤ patchBoundary k C * (r:ℝ)^k
  competitor : ∀ F : Chain d (k+1) (ZMod 2), boundary F = boundary T →
    densityConstant d k * (r:ℝ)^(k+1) / 2 ≤ (F.support.card : ℝ)
  prism_le : (2:ℝ)^d * (2^n - 1) * (boundary T).support.card ≤
    densityConstant d k * (r:ℝ)^(k+1) / 4

/-- For each history the prism restores the boundary. Its average cost
is at most a quarter of the density lower bound. -/
theorem SurvivingPatch.mean_correction (h : SurvivingPatch A r n C) :
    ∃ P : (Fin n → Shift d) → Chain d (k+1) (ZMod 2),
      (∀ σ, boundary (P σ + subdivide (2^n) (iterCoarsen A n σ)) = boundary A) ∧
      average (fun σ => ((P σ).support.card : ℝ)) ≤ densityConstant d k * (r:ℝ)^(k+1) / 4 := by
  obtain ⟨P,hb,hp⟩ := mean_prism h.dim A n
  exact ⟨P,hb,hp.trans h.prism_le⟩

/-- Subtract the mean prism cost from the lower bound for all competitors. -/
theorem SurvivingPatch.survives (h : SurvivingPatch A r n C) :
    densityConstant d k * (r:ℝ)^(k+1) / 4 ≤
      average (fun σ : Fin n → Shift d =>
        ((2:ℝ)^n)^(k+1) * ((iterCoarsen A n σ).support.card : ℝ)) := by
  linarith only [mean_competitor h.dim A n h.competitor, h.prism_le]

/-- Equivalently, the same volume survives on average after subdivision
back onto the original unit grid. -/
theorem SurvivingPatch.mean_subdivided (h : SurvivingPatch A r n C) :
    densityConstant d k * (r:ℝ)^(k+1) / 4 ≤
      average (fun σ : Fin n → Shift d =>
        ((subdivide (2^n) (iterCoarsen A n σ)).support.card : ℝ)) := by
  simp only [card_subdivide_dyadic]
  exact h.survives

/-- A convenient form for counting odd columns before weighting by volume. -/
theorem SurvivingPatch.mean_count (h : SurvivingPatch A r n C) :
    densityConstant d k * (r:ℝ)^(k+1) / 4 ≤
      ((2:ℝ)^n)^(k+1) * average (fun σ : Fin n → Shift d =>
        ((iterCoarsen A n σ).support.card : ℝ)) := by
  rw [← average_mul]
  exact h.survives

private theorem patch_error (he : ε ≤ patchThreshold d k) {t : ℕ} (ht : t ≤ 2*r) :
    ε * (2 * (t:ℝ))^(k+1) ≤ densityConstant d k * (r:ℝ)^(k+1) / 2 := by
  have hε := he.trans (show patchThreshold d k ≤ _ from min_le_right _ _)
  have hl : 2 * (t:ℝ) ≤ 4 * (r:ℝ) := by
    have : (t:ℝ) ≤ 2 * (r:ℝ) := by exact_mod_cast ht
    linarith
  have := densityConstant_pos d k
  calc
    _ ≤ densityConstant d k / (2 * 4^(k+1)) * (4 * (r:ℝ))^(k+1) :=
      mul_le_mul hε (pow_le_pow_left₀ (by positivity) hl _) (by positivity) (by positivity)
    _ = _ := by rw [mul_pow]; field_simp

/-- Every intermediate truncation has substantial mass. Any competitor
with the same boundary must pay at least half the lower bound. -/
theorem patch_lower_bounds (ha : boundary A = 0) (hq : Q ∈ A.support)
    (hr : 0 < r) (he : ε ≤ patchThreshold d k) (hc : Compares A Q.base (2*r) ε)
    {t : ℕ} (ht : t ∈ Finset.Icc r (2*r)) :
    densityConstant d k * (r:ℝ)^(k+1) ≤ ((inBall Q.base t A).support.card : ℝ) ∧
    ∀ F : Chain d (k+1) (ZMod 2), boundary F = boundary (inBall Q.base t A) →
      densityConstant d k * (r:ℝ)^(k+1) / 2 ≤ (F.support.card : ℝ) := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp ht
  have hlow := density_lower ha hq (he.trans (patchThreshold_le d k)) hr (hc.mono (by omega))
  have hsub : ((inBall Q.base r A).support.card : ℝ) ≤ (inBall Q.base t A).support.card :=
    Nat.cast_le.mpr (Finset.card_le_card (inBall_mono Q.base hl A))
  refine ⟨hlow.trans hsub, ?_⟩
  intro F hf
  have hcomp := hc t (hr.trans_le hl) hu F hf
  linarith only [hlow,hsub,hcomp,patch_error he hu]

/-- The surviving patch estimate for every positive integer radius.
The slice and mesh require only local comparisons and an outer mass bound. -/
theorem exists_surviving_patch (ha : boundary A = 0) (hq : Q ∈ A.support)
    (hr : 0 < r) (he : ε ≤ patchThreshold d k) (hc : Compares A Q.base (2*r) ε)
    (hC : 0 ≤ C) (hu : ((inBall Q.base (2*r) A).support.card : ℝ) ≤ C * (r:ℝ)^(k+1)) :
    ∃ t ∈ Finset.Icc r (2*r), ∃ n, SurvivingPatch (inBall Q.base t A) r n C := by
  have hd : k+1 ≤ d := by simpa using Fintype.card_le_of_injective Q.dir Q.dir.injective
  obtain ⟨t,ht,hb⟩ := exists_slice Q.base (show r ≤ 2*r by omega) A ha
  let T := inBall Q.base t A
  have hsize : (T.support.card : ℝ) ≤ C * (r:ℝ)^(k+1) :=
    (Nat.cast_le.mpr (Finset.card_le_card (inBall_mono _ (Finset.mem_Icc.mp ht).2 A))).trans hu
  have hbd : ((boundary T).support.card : ℝ) ≤ patchBoundary k C * (r:ℝ)^k := by
    have hs := (Nat.mul_le_mul_right (boundary T).support.card
      (show r ≤ 2*r+1-r by omega)).trans hb
    apply le_of_mul_le_mul_left _ (show 0 < (r:ℝ) by positivity)
    calc
      _ ≤ 2 * ((k:ℝ)+1) * (inBall Q.base (2*r) A).support.card := by exact_mod_cast hs
      _ ≤ 2 * ((k:ℝ)+1) * (C * (r:ℝ)^(k+1)) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = _ := by unfold patchBoundary; ring
  obtain ⟨n,hn,hn',hcost⟩ := exists_patch_mesh d k
    (show 0 ≤ patchBoundary k C by unfold patchBoundary; positivity) hr
  obtain ⟨hlow,hfill⟩ := patch_lower_bounds ha hq hr he hc ht
  refine ⟨t,ht,n,hd,hr,hn,hn',hlow,hsize,hbd,hfill,?_⟩
  have hn0 : 0 ≤ (2:ℝ)^n - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  calc
    _ ≤ (2:ℝ)^d * (2^n - 1) * (patchBoundary k C * (r:ℝ)^k) :=
      mul_le_mul_of_nonneg_left hbd (by positivity)
    _ ≤ densityConstant d k * (r:ℝ) / 4 * (r:ℝ)^k := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hcost (by positivity)
    _ = _ := by ring

/-- A common bound for the mass in a radius-2r ball divided by r^(k+1). -/
def patchUpper (d k : ℕ) : ℝ := max (inputUpper d k) (selectedUpper d k) * 2^(k+1)

theorem patchUpper_pos (d k : ℕ) : 0 < patchUpper d k :=
  mul_pos ((inputUpper_pos d k).trans_le (le_max_left _ _)) (by positivity)

variable {x y : Fin d → ℤ} {R : ℕ}

/-- Near an input corner, slice the input. Away from the input, maximality
gives exact comparisons for the selected cycle. Both choices have the
same bounds, independent of the particular stopping threshold. -/
theorem Stop.patch_near (h : Stop A ε y R D) (ha : boundary A = 0)
    (he : ε ≤ patchThreshold d k) (hx : x ∈ cornerSet A D)
    (hr : 0 < r) (hs : 4*r < R) :
    ∃ Z : Chain d (k+1) (ZMod 2), (Z = A ∨ Z = D) ∧
      ∃ Q ∈ Z.support, nearVertex x (2*r) Q.base ∧
      ∃ t ∈ Finset.Icc r (2*r), ∃ n,
        SurvivingPatch (inBall Q.base t Z) r n (patchUpper d k) := by
  have he' := he.trans ((patchThreshold_le d k).trans (stopThreshold_le_one d k))
  have hu (Z : Chain d (k+1) (ZMod 2)) (hz : Z = A ∨ Z = D) (z : Fin d → ℤ) :
      ((inBall z (2*r) Z).support.card : ℝ) ≤ patchUpper d k * (r:ℝ)^(k+1) := by
    have hm : ((inBall z (2*r) Z).support.card : ℝ) ≤
        max (inputUpper d k) (selectedUpper d k) * ((2*r : ℕ):ℝ)^(k+1) := by
      rcases hz with rfl | rfl
      · exact (h.input_upper ha he' z (by omega) (by omega)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
      · exact (h.selected_upper ha he' z (by omega) (by omega)).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_pow, patchUpper, mul_assoc] using hm
  by_cases hnear : ∃ Q ∈ A.support, nearVertex x (2*r) Q.base
  · obtain ⟨Q,hq,hxq⟩ := hnear
    have hc : Compares A Q.base (2*r) ε :=
      compares_of_no_stop _ fun s hle hg => (not_le_of_gt (by omega : s < R)) (h.least s hg)
    exact ⟨A,Or.inl rfl,Q,hq,hxq,
      exists_surviving_patch ha hq hr he hc (patchUpper_pos d k).le (hu A (Or.inl rfl) _)⟩
  · have hself : nearVertex x (2*r) x := by intro a; omega
    have hempty : inBall x (2*r) A = 0 := by
      apply Finsupp.support_eq_empty.mp
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro Q hQ
      obtain ⟨hq,ht⟩ := Finset.mem_filter.mp hQ
      exact hnear ⟨Q,hq,((entryRadius_le_iff x Q _).mp ht).1⟩
    have hd : x ∈ D.support.image Cube.base := by
      rcases Finset.mem_union.mp hx with hx' | hx'
      · obtain ⟨Q,hq,heq⟩ := Finset.mem_image.mp hx'
        exact (hnear ⟨Q,hq,by rw [heq]; exact hself⟩).elim
      · exact hx'
    obtain ⟨Q,hq,rfl⟩ := Finset.mem_image.mp hd
    exact ⟨D,Or.inr rfl,Q,hq,hself,
      exists_surviving_patch h.closed hq hr (patchThreshold_pos d k).le
        (h.compares_away hempty) (patchUpper_pos d k).le (hu D (Or.inr rfl) _)⟩

private theorem patch_contained (Z : Chain d (k+1) (ZMod 2))
    {z : Fin d → ℤ} (hz : nearVertex x (2*r) z) {t u : ℕ} (ht : t ≤ 2*r) (hu : 4*r ≤ u) :
    (inBall z t Z).support ⊆ (inBall x u Z).support := by
  intro Q hQ
  simp only [inBall, Finsupp.support_filter, Finset.mem_filter, entryRadius_le_iff] at hQ ⊢
  obtain ⟨hq,hb,hi⟩ := hQ
  refine ⟨hq,fun a => ?_,fun i => ?_⟩
  · have := hz a
    have := hb a
    omega
  · have := hz (Q.dir i)
    have := hi i
    omega

/-- Inside every radius-u ball about S, for 5 ≤ u ≤ R, find a patch at
a comparable scale. All its occupied cubes lie wholly in the requested
ball and come from one of the two cycles. For smaller u the later graph
selection can use the centre alone. -/
theorem Stop.surviving_patch (h : Stop A ε y R D) (ha : boundary A = 0)
    (he : ε ≤ patchThreshold d k) (hx : x ∈ cornerSet A D)
    {u : ℕ} (hu : 5 ≤ u) (hle : u ≤ R) :
    ∃ (r n : ℕ) (T : Chain d (k+1) (ZMod 2)), 4*r < u ∧ u ≤ 8*r ∧
      (T.support ⊆ (inBall x u A).support ∨ T.support ⊆ (inBall x u D).support) ∧
      SurvivingPatch T r n (patchUpper d k) := by
  let r := (u-1)/4
  have hr : 0 < r := by unfold r; omega
  have hs : 4*r < u := by unfold r; omega
  obtain ⟨Z,hz,Q,_,hq,t,ht,n,hp⟩ := h.patch_near ha he hx hr (hs.trans_le hle)
  have hc := patch_contained Z hq (Finset.mem_Icc.mp ht).2 hs.le
  refine ⟨r,n,_,hs,by unfold r; omega,?_,hp⟩
  rcases hz with rfl | rfl
  · exact Or.inl hc
  · exact Or.inr hc

/-- Choose the threshold once for all cycles. Every corner of the resulting
stopping configuration then has a surviving patch at every relevant scale. -/
theorem exists_stop_with_patches (ha : boundary A = 0) (hn : A ≠ 0)
    (he : ε ≤ patchThreshold d k) :
    ∃ y R D, Stop A ε y R D ∧
      ∀ x ∈ cornerSet A D, ∀ u : ℕ, 5 ≤ u → u ≤ R →
        ∃ (r n : ℕ) (T : Chain d (k+1) (ZMod 2)), 4*r < u ∧ u ≤ 8*r ∧
          (T.support ⊆ (inBall x u A).support ∨ T.support ⊆ (inBall x u D).support) ∧
          SurvivingPatch T r n (patchUpper d k) := by
  obtain ⟨y,R,D,h⟩ := exists_stopping_box ha hn (he.trans (patchThreshold_le d k))
  exact ⟨y,R,D,h,fun _ hx _ hu hle => h.surviving_patch ha he hx hu hle⟩

end FIFN.Young
