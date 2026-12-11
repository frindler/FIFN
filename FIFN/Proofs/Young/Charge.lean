module

public import FIFN.Proofs.Young.Packing

/-! # Counting faces and corners for changes of label

The smallest occupied level in a family determines a short interval
of possible levels. Apply the single-level anchor count on each one.
The lower density estimate supplies corners even at the unit mesh.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

/-- A family with mesh ratios at most 2^m occupies at most m+1 levels.
Count the faces themselves, even if their anchors coincide. -/
theorem fits.face_count {d k R : ℕ} {b : Fin d → ℤ} {D : Chain d (k+1) (ZMod 2)}
    (hd : fits b R D) {F : Finset (LevelFace d (k+1))} (hf : F ⊆ levelFaces b D R)
    (x : Fin d → ℤ) (m L : ℕ)
    (scale : ∀ i ∈ F, ∀ j ∈ F, faceMesh i ≤ 2^m * faceMesh j)
    (near : ∀ i ∈ F, gridDist x (faceAnchor b D i) ≤ L * faceMesh i) :
    F.card ≤ (m+1) * boxCount d (k+1) L := by
  rcases F.eq_empty_or_nonempty with rfl | h
  · simp
  obtain ⟨j,hj,hmin⟩ := F.exists_min_image Prod.fst h
  let B (n : ℕ) := (dyadicLevel b D n).support.filter fun P =>
    nearVertex x (L * 2^n) (anchor b D n P)
  let I := Finset.Icc j.1 (m+j.1)
  have sub : F ⊆ I.biUnion (fun n => (B n).image (Prod.mk n)) := by
    intro i hi
    have hu : i.1 ≤ m+j.1 := by
      apply (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp
      rw [pow_add]
      exact scale i hi j hj
    exact Finset.mem_biUnion.mpr ⟨i.1,Finset.mem_Icc.mpr ⟨hmin i hi,hu⟩,
      Finset.mem_image.mpr ⟨i.2,Finset.mem_filter.mpr
        ⟨hd.mem_levelFaces.mp (hf hi),nearVertex_iff_gridDist.mpr (near i hi)⟩,rfl⟩⟩
  have bound (n : ℕ) : ((B n).image (Prod.mk n)).card ≤ boxCount d (k+1) L :=
    Finset.card_image_le.trans (anchor_count b D n x le_rfl)
  have card : I.card = m+1 := by
    unfold I
    rw [Nat.card_Icc]
    omega
  apply ((Finset.card_le_card sub).trans Finset.card_biUnion_le).trans
  simpa only [Finset.sum_const, smul_eq_mul, card] using
    (Finset.sum_le_sum (s := I) (fun n _ => bound n))

/-- Count the same incidences first by charge and then by point. -/
theorem sum_card_le_overlap {α β : Type} [DecidableEq β] (E : Finset α) (B : Finset β)
    (C : α → Finset β) (M : ℕ) (sub : ∀ e ∈ E, C e ⊆ B)
    (overlap : ∀ z ∈ B, (E.filter (fun e => z ∈ C e)).card ≤ M) :
    (∑ e ∈ E, (C e).card) ≤ M * B.card := by
  calc
    _ = ∑ e ∈ E, ∑ z ∈ B, if z ∈ C e then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro e he
      rw [Finset.sum_boole, Finset.filter_mem_eq_of_subset (sub e he), Nat.cast_id]
    _ ≤ ∑ _z ∈ B, M := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun z hz => by simpa using overlap z hz
    _ = _ := by simp [mul_comm]

/-- Ordered pairs with at most M possible endpoints in total. -/
theorem card_le_sq_of_endpoints {α : Type} [DecidableEq α] (E : Finset (α × α)) {M : ℕ}
    (h : (E.image Prod.fst ∪ E.image Prod.snd).card ≤ M) : E.card ≤ M^2 := by
  let V := E.image Prod.fst ∪ E.image Prod.snd
  have sub : E ⊆ V ×ˢ V := fun _ he => Finset.mem_product.mpr
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ he),
     Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)⟩
  rw [sq]
  exact (Finset.card_le_card sub).trans (by rw [Finset.card_product]; exact Nat.mul_le_mul h h)

variable {d k R : ℕ} {A D : Chain d (k+1) (ZMod 2)} {b : Fin d → ℤ} {ε : ℝ}

def cornerBall (S : Finset (Fin d → ℤ)) (x : Fin d → ℤ) (r : ℕ) :=
  S.filter (nearVertex x r)

theorem mem_cornerBall {S : Finset (Fin d → ℤ)} {x z : Fin d → ℤ} {r : ℕ} :
    z ∈ cornerBall S x r ↔ z ∈ S ∧ gridDist x z ≤ r := by
  rw [cornerBall, Finset.mem_filter, nearVertex_iff_gridDist]

/-- The lower count in (G), extended to radius zero. -/
theorem Stop.corner_lower (hs : Stop A ε b R D) (ha : boundary A = 0)
    (he : ε ≤ patchThreshold d k) {x : Fin d → ℤ} (hx : x ∈ cornerSet A D)
    {r : ℕ} (hr : r ≤ R) :
    graphLower d k * ((max 1 r : ℕ) : ℝ)^(k+1) ≤
      ((cornerBall (cornerSet A D) x r).card : ℝ) := by
  rcases r.eq_zero_or_pos with rfl | h
  · have hm : x ∈ cornerBall (cornerSet A D) x 0 :=
      mem_cornerBall.mpr ⟨hx, (gridDist_eq_zero.mpr rfl).le⟩
    have h₁ : graphLower d k ≤ 1 :=
      (min_le_right _ _).trans (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
    simpa using h₁.trans (Nat.one_le_cast.mpr (Finset.card_pos.mpr ⟨x,hm⟩))
  · rw [max_eq_right h]
    obtain ⟨_,_,_,hc,hs',_⟩ := hs.graph_estimate ha he hx h hr
    exact hc.trans (Nat.cast_le.mpr hs')

/-- For neighbouring meshes the larger side t is at most four times
the effective radius of the charged ball. -/
theorem Stop.half_mesh_lower (hs : Stop A ε b R D) (ha : boundary A = 0)
    (he : ε ≤ patchThreshold d k) {j : LevelFace d (k+1)} (hj : j ∈ levelFaces b D R)
    {t : ℕ} (ht : t ≤ 2 * faceMesh j) :
    graphLower d k * (t:ℝ)^(k+1) ≤
      (4:ℝ)^(k+1) * ((cornerBall (cornerSet A D) (faceAnchor b D j) (faceMesh j / 2)).card : ℝ) := by
  have hf := hs.contained.mem_levelFaces.mp hj
  have hr : faceMesh j / 2 ≤ R := (Nat.div_le_self _ _).trans (hs.contained.mesh_le hf)
  have hc := hs.corner_lower ha he (hs.anchor_mem hf).1 hr
  have ht' : t ≤ 4 * max 1 (faceMesh j / 2) := by
    apply ht.trans
    unfold faceMesh
    cases j.1 <;> simp only [pow_zero, pow_succ] <;> omega
  have h : (t:ℝ) ≤ 4 * ((max 1 (faceMesh j / 2) : ℕ) : ℝ) := by exact_mod_cast ht'
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h (k+1))
    (graphLower_pos d k).le
  rw [mul_pow, mul_left_comm] at hp
  exact hp.trans (mul_le_mul_of_nonneg_left hc (by positivity))

end FIFN.Young
