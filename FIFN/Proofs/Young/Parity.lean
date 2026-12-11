module

public import FIFN.Proofs.Young.Mixed
public import FIFN.Proofs.Young.Blocks

/-! # Odd columns in one transverse block

A compressed coefficient sums precisely one column in its block. Over
`ZMod 2` it records the parity of the number of occupied cubes there.
Within each block the parallel coordinates distinguish the compressed
cubes, so we can pigeonhole directly on their support.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

variable {d p n : ℕ}

/-- The parallel coordinates indexing a column. -/
def site {q : ℕ} (J : Fin p ↪o Fin d) (Q : Cube d q) : Fin p → ℤ := fun i => Q.base (J i)

/-- Occupied cubes parallel to `J` above the given site. -/
def column (J : Fin p ↪o Fin d) (V : Chain d p (ZMod 2)) (y : Fin p → ℤ) :=
  V.support.filter (fun Q => Q.dir = J ∧ site J Q = y)

def oddSites (J : Fin p ↪o Fin d) (V : Chain d p (ZMod 2)) :=
  (V.support.image (site J)).filter (fun y => Odd (column J V y).card)

theorem mem_oddSites {J : Fin p ↪o Fin d} {V : Chain d p (ZMod 2)} {y : Fin p → ℤ} :
    y ∈ oddSites J V ↔ Odd (column J V y).card := by
  refine ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨?_,h⟩⟩
  have hp : 0 < (column J V y).card := by obtain ⟨m,hm⟩ := h; omega
  obtain ⟨Q,hQ⟩ := Finset.card_pos.mp hp
  obtain ⟨hv,_,hy⟩ := Finset.mem_filter.mp hQ
  exact Finset.mem_image.mpr ⟨Q,hv,hy⟩

/-- Lattice of transverse coordinates for a fixed base direction. -/
abbrev Height (J : Fin p ↪o Fin d) := {a // a ∉ axes J} → ℤ

def heightOf {q : ℕ} (J : Fin p ↪o Fin d) (Q : Cube d q) : Height J := fun a => Q.base a

/-- The heights in a column, in the complementary coordinates. -/
def heights (J : Fin p ↪o Fin d) (V : Chain d p (ZMod 2)) (y : Fin p → ℤ) :=
  (column J V y).image (heightOf J)

/-- Distinct parallel cubes at the same site have distinct heights. -/
theorem height_injOn (J : Fin p ↪o Fin d) (V : Chain d p (ZMod 2)) (y : Fin p → ℤ) :
    Set.InjOn (heightOf J) (column J V y : Set (Cube d p)) := by
  intro P hp Q hq he
  obtain ⟨_,hd,hs⟩ := Finset.mem_filter.mp hp
  obtain ⟨_,hd',hs'⟩ := Finset.mem_filter.mp hq
  apply Cube.ext _ (hd.trans hd'.symm)
  funext a
  by_cases ha : a ∈ axes J
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact congrFun (hs.trans hs'.symm) i
  · exact congrFun he ⟨a,ha⟩

theorem card_heights (J : Fin p ↪o Fin d) (V : Chain d p (ZMod 2)) (y : Fin p → ℤ) :
    (heights J V y).card = (column J V y).card :=
  Finset.card_image_of_injOn (height_injOn J V y)

theorem mem_oddSites_iff_heights {J : Fin p ↪o Fin d} {V : Chain d p (ZMod 2)} {y : Fin p → ℤ} :
    y ∈ oddSites J V ↔ Odd (heights J V y).card := by
  rw [card_heights, mem_oddSites]

/-- All the heights lie in the same product of intervals of length `2^n`. -/
theorem height_in_block {σ : Fin n → Shift d} {J : Fin p ↪o Fin d} {w : Fin d → ℤ}
    {T : Chain d p (ZMod 2)} {y : Fin p → ℤ}
    {z : {a // a ∉ axes J} → ℤ} (hz : z ∈ heights J (blockChain σ (axes J) w T) y)
    (a : {a // a ∉ axes J}) :
    2^n * w a - idxOffset σ a ≤ z a ∧ z a < 2^n * w a - idxOffset σ a + 2^n := by
  obtain ⟨Q,hq,rfl⟩ := Finset.mem_image.mp hz
  have ht := (Finset.mem_filter.mp hq).1
  rw [blockChain, Finsupp.support_filter, Finset.mem_filter] at ht
  apply (idx_eq_iff σ a _ _).mp
  simpa [label,a.property,heightOf] using congrFun ht.2.1 a

theorem compressed_le (σ : Fin n → Shift d) (J : Fin p ↪o Fin d)
    (T : Chain d p (ZMod 2)) : (compressed σ J T).support.card ≤ T.support.card := by
  refine (Finset.card_le_card Finsupp.mapDomain_support).trans (Finset.card_image_le.trans ?_)
  rw [parallelPart, Finsupp.support_filter]
  exact Finset.card_filter_le _ _

private theorem label_snap (σ : Fin n → Shift d) (J : Fin p ↪o Fin d) (Q : Cube d p) :
    label σ (axes J) (snap σ J Q) = label σ (axes J) Q := by
  funext a
  by_cases h : a ∈ axes J <;> simp [label, snap, h, idx_rep]

private theorem site_snap (σ : Fin n → Shift d) (J : Fin p ↪o Fin d) (Q : Cube d p) :
    site J (snap σ J Q) = site J Q := by
  funext i
  simp [site, snap, mem_axes]

private theorem snap_eq {σ : Fin n → Shift d} {J : Fin p ↪o Fin d} {P Q : Cube d p}
    (hd : P.dir = Q.dir) (hl : label σ (axes J) P = label σ (axes J) Q)
    (hs : site J P = site J Q) : snap σ J P = snap σ J Q := by
  refine Cube.ext ?_ (by exact hd)
  funext a
  by_cases ha : a ∈ axes J
  · simp only [snap, ite_eq_left ha]
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    exact congrFun hs i
  · have h := congrFun hl a
    simp only [label, ite_eq_right ha] at h
    simp [snap,ha,h]

/-- The entire fibre contributes, since parallel cubes cannot cross a transverse cut. -/
theorem compressed_snap (σ : Fin n → Shift d) (J : Fin p ↪o Fin d)
    (T : Chain d p (ZMod 2)) {Q : Cube d p} (hq : Q.dir = J) :
    compressed σ J T (snap σ J Q) =
      ((column J (blockChain σ (axes J) (label σ (axes J) Q) T) (site J Q)).card : ZMod 2) := by
  have hf : ((parallelPart J T).support.filter fun P => snap σ J P = snap σ J Q) =
      column J (blockChain σ (axes J) (label σ (axes J) Q) T) (site J Q) := by
    ext P
    simp only [parallelPart, column, blockChain, Finsupp.support_filter, Finset.mem_filter]
    constructor
    · rintro ⟨⟨ht,hp⟩,e⟩
      have hl := congrArg (label σ (axes J)) e
      have hs := congrArg (site J) e
      rw [label_snap, label_snap] at hl
      rw [site_snap, site_snap] at hs
      exact ⟨⟨ht,hl,fun i hn => (hn (hp.symm ▸ mem_axes J i)).elim⟩,hp,hs⟩
    · rintro ⟨⟨ht,hl,_⟩,hp,hs⟩
      exact ⟨⟨ht,hp⟩,snap_eq (hp.trans hq.symm) hl hs⟩
  rw [compressed, Finsupp.mapDomain_apply_eq_sum, ← hf]
  refine (Finset.sum_congr rfl (g := fun _ => (1 : ZMod 2)) ?_).trans (by simp)
  intro P hp
  exact (show ∀ z : ZMod 2, z ≠ 0 → z = 1 by decide) _
    (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hp).1)

/-- Pigeonhole over the labels of the original support. In each fibre the
site map embeds the compressed support into the odd sites of the block. -/
theorem large_block (σ : Fin n → Shift d) (J : Fin p ↪o Fin d)
    (T : Chain d p (ZMod 2)) (ht : T.support.Nonempty) :
    ∃ w ∈ T.support.image (label σ (axes J)),
      (compressed σ J T).support.card ≤ (T.support.image (label σ (axes J))).card *
        (oddSites J (blockChain σ (axes J) w T)).card := by
  have pre {R : Cube d p} (h : R ∈ (compressed σ J T).support) :
      ∃ Q ∈ T.support, Q.dir = J ∧ snap σ J Q = R := by
    obtain ⟨Q,hQ,e⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support h)
    rw [parallelPart, Finsupp.support_filter, Finset.mem_filter] at hQ
    exact ⟨Q,hQ.1,hQ.2,e⟩
  obtain ⟨w,hw,hm⟩ := (T.support.image (label σ (axes J))).exists_max_image
    (fun v => (oddSites J (blockChain σ (axes J) v T)).card) (ht.image _)
  refine ⟨w,hw,?_⟩
  rw [Nat.mul_comm]
  apply Finset.card_le_mul_card_image_of_maps_to (f := label σ (axes J))
  · intro R h
    obtain ⟨Q,hQ,_,rfl⟩ := pre h
    rw [label_snap]
    exact Finset.mem_image_of_mem _ hQ
  intro v hv
  refine le_trans ?_ (hm v hv)
  apply Finset.card_le_card_of_injOn (site J)
  · intro R h
    obtain ⟨hr,hl⟩ := Finset.mem_filter.mp h
    obtain ⟨Q,_,hq,rfl⟩ := pre hr
    rw [label_snap] at hl
    rw [Finset.mem_coe, site_snap, ← hl, mem_oddSites, ← Nat.not_even_iff_odd,
      ← ZMod.natCast_eq_zero_iff_even, ← compressed_snap σ J T hq]
    exact Finsupp.mem_support_iff.mp hr
  · intro R hr S hs he
    obtain ⟨hr,hrv⟩ := Finset.mem_filter.mp hr
    obtain ⟨hs,hsv⟩ := Finset.mem_filter.mp hs
    obtain ⟨P,_,hp,rfl⟩ := pre hr
    obtain ⟨Q,_,hq,rfl⟩ := pre hs
    rw [label_snap] at hrv hsv
    rw [site_snap, site_snap] at he
    exact snap_eq (hp.trans hq.symm) (hrv.trans hsv.symm) he

end FIFN.Young
