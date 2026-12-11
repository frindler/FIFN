module

public import FIFN.Proofs.Young.Parity

/-! # Many odd columns in one transverse block

Charge each cube crossing a dyadic cut a fixed multiple of the mesh.
Maximizing the odd count minus this charge controls the boundary of
every block at once. Only boundedly many blocks meet the patch.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

variable {d k r n : ℕ} {C : ℝ} {T : Chain d (k+1) (ZMod 2)}

/-- Pay for cuts out of half the guaranteed mean gain. -/
private theorem choose_weighted {α : Type*} [Fintype α] [Nonempty α]
    (gain cost : α → ℝ) {L w : ℝ}
    (hg : L ≤ average gain) (hc : w * average cost ≤ L / 2) :
    ∃ a, L / 2 + w * cost a ≤ gain a := by
  obtain ⟨a,_,hm⟩ := Finset.univ.exists_max_image
    (fun b => gain b - w * cost b) Finset.univ_nonempty
  have h := average_mono (fun b => hm b (Finset.mem_univ _))
  rw [average_const, average_sub, average_mul] at h
  exact ⟨a, by linarith⟩

/-- Price per unit mesh of a cube crossing a cut. -/
def cutPrice (d k : ℕ) (C : ℝ) : ℝ := directionLower d k / patchBoundary k C

theorem cutPrice_pos (d k : ℕ) (hc : 0 < C) : 0 < cutPrice d k C := by
  have := directionLower_pos d k
  unfold cutPrice patchBoundary
  positivity

/-- One choice retains half the directional lower bound even after
charging for every cut, including those in the base directions. -/
theorem SurvivingPatch.choose_shifts (h : SurvivingPatch T r n C) (hc : 0 < C) :
    ∃ (J : Fin (k+1) ↪o Fin d) (σ : Fin n → Shift d),
      directionLower d k * (r:ℝ)^(k+1) / 2 +
        cutPrice d k C * (2:ℝ)^n * cutCount σ T ≤ (compressed σ J T).support.card := by
  obtain ⟨J,hj⟩ := h.direction
  refine ⟨J, choose_weighted _ (fun σ => (cutCount σ T : ℝ)) hj ?_⟩
  have hp := cutPrice_pos d k hc
  calc
    _ ≤ cutPrice d k C * (2:ℝ)^n * (((k+1:ℕ):ℝ) * T.support.card / (2:ℝ)^n) :=
      mul_le_mul_of_nonneg_left (average_cut T n) (by positivity)
    _ = cutPrice d k C * ((k:ℝ)+1) * T.support.card := by push_cast; field_simp
    _ ≤ cutPrice d k C * ((k:ℝ)+1) * (C * (r:ℝ)^(k+1)) :=
      mul_le_mul_of_nonneg_left h.mass_le (by positivity)
    _ = _ := by unfold cutPrice patchBoundary; field_simp

/-- The original boundary plus the facets charged to cut cubes. -/
def columnBoundary (d k : ℕ) (C : ℝ) : ℝ :=
  patchBoundary k C + 2 * ((k:ℝ)+1) *
    (C * patchFactor d k (patchBoundary k C) / cutPrice d k C)

theorem columnBoundary_pos (d k : ℕ) (hc : 0 < C) : 0 < columnBoundary d k C := by
  have := cutPrice_pos d k hc
  have := patchFactor_pos d k (patchBoundary k C)
  unfold columnBoundary
  exact add_pos (by unfold patchBoundary; positivity) (by positivity)

private theorem SurvivingPatch.control_boundary (h : SurvivingPatch T r n C) (hc : 0 < C)
    {σ : Fin n → Shift d}
    (hcut : cutPrice d k C * (2:ℝ)^n * cutCount σ T ≤ (T.support.card : ℝ))
    (I : Finset (Fin d)) (w : Fin d → ℤ) :
    ((boundary (blockChain σ I w T)).support.card : ℝ) ≤ columnBoundary d k C * (r:ℝ)^k := by
  have hp := cutPrice_pos d k hc
  have hf := patchFactor_pos d k (patchBoundary k C)
  have hs : (cutCount σ T : ℝ) ≤
      C * patchFactor d k (patchBoundary k C) / cutPrice d k C * (r:ℝ)^k := by
    apply le_of_mul_le_mul_left _ (show 0 < cutPrice d k C * (2:ℝ)^n by positivity)
    calc
      _ ≤ C * (r:ℝ)^(k+1) := hcut.trans h.mass_le
      _ ≤ C * ((r:ℝ)^k * (patchFactor d k (patchBoundary k C) * (2:ℝ)^n)) := by
        rw [pow_succ]
        gcongr
        exact h.radius_le
      _ = _ := by field_simp
  have hb := (Nat.cast_le (α := ℝ)).mpr (block_boundary σ I w T)
  push_cast at hb
  unfold columnBoundary
  rw [add_mul, mul_assoc (2 * _)]
  exact hb.trans (add_le_add h.boundary_le (mul_le_mul_of_nonneg_left hs (by positivity)))

/-- An enclosing ball of radius at most 8r meets at most this many labels. -/
def blockLimit (d k : ℕ) (C : ℝ) : ℕ :=
  (2 * ⌈8 * patchFactor d k (patchBoundary k C)⌉₊ + 1)^d

def columnLower (d k : ℕ) (C : ℝ) : ℝ :=
  directionLower d k / (2 * blockLimit d k C)

theorem columnLower_pos (d k : ℕ) (C : ℝ) : 0 < columnLower d k C := by
  have := directionLower_pos d k
  unfold columnLower blockLimit
  positivity

private theorem SurvivingPatch.labels (h : SurvivingPatch T r n C)
    {x : Fin d → ℤ} (hx : ∀ Q ∈ T.support, nearVertex x (8*r) Q.base)
    (σ : Fin n → Shift d) (I : Finset (Fin d)) :
    (T.support.image (label σ I)).card ≤ blockLimit d k C := by
  let L := ⌈8 * patchFactor d k (patchBoundary k C)⌉₊
  have hb : (8:ℝ) * r ≤ (L:ℝ) * 2^n := by
    calc
      _ ≤ 8 * (patchFactor d k (patchBoundary k C) * 2^n) := by gcongr; exact h.radius_le
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
  have hi : (8:ℤ) * r ≤ (L:ℤ) * 2^n := by exact_mod_cast hb
  apply label_count σ I T x L
  intro Q hq a
  have := hx Q hq a
  omega

/-- Three estimates for the same restriction, which retains cubes in every direction. -/
structure ManyColumns (J : Fin (k+1) ↪o Fin d) (V : Chain d (k+1) (ZMod 2))
    (r : ℕ) (C : ℝ) : Prop where
  many : columnLower d k C * (r:ℝ)^(k+1) ≤ ((oddSites J V).card : ℝ)
  mass_le : (V.support.card : ℝ) ≤ C * (r:ℝ)^(k+1)
  boundary_le : ((boundary V).support.card : ℝ) ≤ columnBoundary d k C * (r:ℝ)^k

/-- Extract one direction, one history and one occupied transverse block. -/
theorem SurvivingPatch.odd_block (h : SurvivingPatch T r n C)
    {x : Fin d → ℤ} (hx : ∀ Q ∈ T.support, nearVertex x (8*r) Q.base) :
    ∃ (J : Fin (k+1) ↪o Fin d) (σ : Fin n → Shift d) (w : Fin d → ℤ),
      w ∈ T.support.image (label σ (axes J)) ∧
      ManyColumns J (blockChain σ (axes J) w T) r C := by
  have hr := h.positive
  have hm := (mul_pos (densityConstant_pos d k)
    (show 0 < (r:ℝ)^(k+1) by positivity)).trans_le h.mass_ge
  have hc := pos_of_mul_pos_left (hm.trans_le h.mass_le) (by positivity)
  obtain ⟨J,σ,hs⟩ := h.choose_shifts hc
  obtain ⟨w,hw,hw'⟩ := large_block σ J T (Finset.card_pos.mp (by exact_mod_cast hm))
  have hp := cutPrice_pos d k hc
  have hd := directionLower_pos d k
  refine ⟨J,σ,w,hw,⟨?_,?_,?_⟩⟩
  · have hb := hw'.trans (Nat.mul_le_mul_right _ (h.labels hx σ (axes J)))
    have hl : directionLower d k * (r:ℝ)^(k+1) / 2 ≤
        (blockLimit d k C : ℝ) * (oddSites J (blockChain σ (axes J) w T)).card :=
      ((le_add_of_nonneg_right (by positivity)).trans hs).trans (by exact_mod_cast hb)
    unfold columnLower
    rw [div_mul_eq_mul_div, div_le_iff₀ (by unfold blockLimit; positivity)]
    linarith only [hl]
  · exact (Nat.cast_le.mpr (Finset.card_le_card (block_subset σ (axes J) w T))).trans h.mass_le
  · apply h.control_boundary hc
    exact ((le_add_of_nonneg_left (by positivity)).trans hs).trans
      (Nat.cast_le.mpr (compressed_le σ J T))

variable {A D : Chain d (k+1) (ZMod 2)} {ε : ℝ} {x y : Fin d → ℤ} {R u : ℕ}

/-- In each requested ball, all three estimates hold for a single block
of one local patch. The mesh and the patch radius are both comparable to u. -/
theorem Stop.odd_block (h : Stop A ε y R D) (ha : boundary A = 0)
    (he : ε ≤ patchThreshold d k) (hx : x ∈ cornerSet A D) (hu : 5 ≤ u) (hle : u ≤ R) :
    ∃ (r n : ℕ) (T : Chain d (k+1) (ZMod 2)) (J : Fin (k+1) ↪o Fin d)
      (σ : Fin n → Shift d) (w : Fin d → ℤ),
      4*r < u ∧ u ≤ 8*r ∧
      (T.support ⊆ (inBall x u A).support ∨ T.support ⊆ (inBall x u D).support) ∧
      SurvivingPatch T r n (patchUpper d k) ∧
      w ∈ T.support.image (label σ (axes J)) ∧
      ManyColumns J (blockChain σ (axes J) w T) r (patchUpper d k) := by
  obtain ⟨r,n,T,hr,hr',ht,hp⟩ := h.surviving_patch ha he hx hu hle
  have near : ∀ Q ∈ T.support, nearVertex x (8*r) Q.base := by
    intro Q hq
    have hb : entryRadius x Q ≤ u := by
      rcases ht with h | h <;> exact (Finset.mem_filter.mp (h hq)).2
    exact ((entryRadius_le_iff x Q _).mp (hb.trans hr')).1
  obtain ⟨J,σ,w,hw,hv⟩ := hp.odd_block near
  exact ⟨r,n,T,J,σ,w,hr,hr',ht,hp,hw,hv⟩

/-- A form at the requested radius for subsequent parity tests. All occupied
cubes, including the nonparallel ones, come from the same source cycle. -/
theorem Stop.many_odd_columns (h : Stop A ε y R D) (ha : boundary A = 0)
    (he : ε ≤ patchThreshold d k) (hx : x ∈ cornerSet A D) (hu : 5 ≤ u) (hle : u ≤ R) :
    ∃ (J : Fin (k+1) ↪o Fin d) (V : Chain d (k+1) (ZMod 2)),
      (V.support ⊆ (inBall x u A).support ∨ V.support ⊆ (inBall x u D).support) ∧
      columnLower d k (patchUpper d k) / 8^(k+1) * (u:ℝ)^(k+1) ≤ ((oddSites J V).card : ℝ) ∧
      (V.support.card : ℝ) ≤ patchUpper d k * (u:ℝ)^(k+1) ∧
      ((boundary V).support.card : ℝ) ≤ columnBoundary d k (patchUpper d k) * (u:ℝ)^k := by
  obtain ⟨r,n,T,J,σ,w,hr,hr',ht,_,_,hv⟩ := h.odd_block ha he hx hu hle
  have hs := block_subset σ (axes J) w T
  have hl : (r:ℝ) ≤ u := by exact_mod_cast (show r ≤ u by omega)
  have hh : (u:ℝ) / 8 ≤ r := (div_le_iff₀' (by norm_num)).mpr (by exact_mod_cast hr')
  refine ⟨J,_,ht.imp (hs.trans ·) (hs.trans ·),?_,hv.mass_le.trans ?_,hv.boundary_le.trans ?_⟩
  · rw [div_mul_eq_mul_div, mul_div_assoc, ← div_pow]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hh _)
      (columnLower_pos d k _).le).trans hv.many
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl _) (patchUpper_pos d k).le
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hl _)
      (columnBoundary_pos d k (patchUpper_pos d k)).le

end FIFN.Young
