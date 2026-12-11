module

public import FIFN.Proofs.Young.Translation
public import FIFN.Proofs.Young.Fibres

/-! # Successive dyadic coarsenings and their original faces

Filter out collapsed cubes and group the remaining coefficients by
target. Cancellation can only remove targets from the support.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

variable {d p n : ℕ}

theorem iter_eq_mapDomain (T : Chain d p (ZMod 2)) (σ : Fin n → Shift d) :
    iterCoarsen T n σ = Finsupp.mapDomain (target σ) (T.filter (live σ)) := by
  induction T using Finsupp.induction_linear with
  | zero => rw [iter_zero, Finsupp.filter_zero, Finsupp.mapDomain_zero]
  | add A B ha hb => rw [iter_add, ha, hb, Finsupp.filter_add, Finsupp.mapDomain_add]
  | single Q v =>
    rw [iter_single]
    split
    · rename_i h
      rw [Finsupp.filter_single_of_pos _ h, Finsupp.mapDomain_single]
    · rename_i h
      rw [Finsupp.filter_single_of_neg _ h, Finsupp.mapDomain_zero]

theorem exists_live_source {σ : Fin n → Shift d} {T : Chain d p (ZMod 2)} {P : Cube d p}
    (hp : P ∈ (iterCoarsen T n σ).support) :
    ∃ Q ∈ T.support, live σ Q ∧ target σ Q = P := by
  rw [iter_eq_mapDomain] at hp
  obtain ⟨Q,hq,eq⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hp)
  rw [Finsupp.support_filter, Finset.mem_filter] at hq
  exact ⟨Q,hq.1,hq.2,eq⟩

theorem idxOffset_zero (n : ℕ) (a : Fin d) :
    idxOffset (fun _ : Fin n => fun _ => false) a = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [idxOffset, ih]

theorem idx_zero_eq (n : ℕ) (a : Fin d) (z y : ℤ) :
    idx (fun _ : Fin n => fun _ => false) a z = y ↔
      2^n * y ≤ z ∧ z < 2^n * y + 2^n := by
  rw [idx_eq_iff, idxOffset_zero, sub_zero]

/-- Level n is stored in units of the mesh 2^n, with origin b. Use
the same downward rounding at every step. -/
def dyadicLevel (b : Fin d → ℤ) (T : Chain d p (ZMod 2)) (n : ℕ) : Chain d p (ZMod 2) :=
  iterCoarsen (moveChain (-b) T) n (fun _ _ => false)

theorem dyadicLevel_zero (b : Fin d → ℤ) (T : Chain d p (ZMod 2)) :
    dyadicLevel b T 0 = moveChain (-b) T := rfl

theorem moveChain_level_zero (b : Fin d → ℤ) (T : Chain d p (ZMod 2)) :
    moveChain b (dyadicLevel b T 0) = T := by
  simpa only [dyadicLevel_zero, neg_neg] using moveChain_neg (-b) T

theorem dyadicLevel_succ (b : Fin d → ℤ) (T : Chain d p (ZMod 2)) (n : ℕ) :
    dyadicLevel b T (n+1) = coarsen (fun _ => false) (dyadicLevel b T n) := rfl

theorem dyadicLevel_closed {T : Chain d (p+1) (ZMod 2)} (ht : boundary T = 0)
    (b : Fin d → ℤ) (n : ℕ) : boundary (dyadicLevel b T n) = 0 :=
  iterCoarsen_cycle (by rw [boundary_moveChain, ht, map_zero]) n _

variable {b : Fin d → ℤ} {T : Chain d p (ZMod 2)} {P : Cube d p}

/-- Even after cancellations, an occupied face has an original face
that survives every step and maps onto it. -/
theorem exists_level_source (hp : P ∈ (dyadicLevel b T n).support) :
    ∃ Q ∈ T.support,
      live (fun _ : Fin n => fun _ => false) (moveCube (-b) Q) ∧
      target (fun _ : Fin n => fun _ => false) (moveCube (-b) Q) = P := by
  obtain ⟨F,hf,hl,he⟩ := exists_live_source hp
  rw [support_moveChain] at hf
  obtain ⟨Q,hq,rfl⟩ := Finset.mem_image.mp hf
  exact ⟨Q,hq,hl,he⟩

/-- Past the box side all vertices round to zero. Every positive-dimensional
face then loses an active edge, including faces touching the upper wall. -/
theorem fits.dyadicLevel_eq_zero {k R : ℕ} {D : Chain d (k+1) (ZMod 2)}
    (hd : fits b R D) (hr : R < 2^n) : dyadicLevel b D n = 0 := by
  by_contra hn
  obtain ⟨P,hp⟩ := Finsupp.support_nonempty_iff.mpr hn
  obtain ⟨Q,hq,hl,_⟩ := exists_level_source hp
  obtain ⟨hb,ht⟩ := hd Q hq
  let a := Q.dir 0
  have low := (hb a).1
  have high : Q.base a + 1 ≤ b a + R := ht 0
  have h : (R:ℤ) < 2^n := by exact_mod_cast hr
  have hz (z : ℤ) (hlo : b a ≤ z) (hhi : z ≤ b a + R) :
      idx (fun _ : Fin n => fun _ => false) a (-b a + z) = 0 := by
    rw [idx_zero_eq, mul_zero]
    omega
  apply hl 0
  change idx _ a (-b a + Q.base a + 1) = idx _ a (-b a + Q.base a)
  rw [add_assoc, hz _ (by omega) high, hz _ low (by omega)]

/-- Only meshes within the stopping range can contribute faces. -/
theorem fits.mesh_le {k R : ℕ} {D : Chain d (k+1) (ZMod 2)} {F : Cube d (k+1)}
    (hd : fits b R D) (hf : F ∈ (dyadicLevel b D n).support) : 2^n ≤ R := by
  by_contra! hr
  rw [hd.dyadicLevel_eq_zero hr] at hf
  simp at hf

end FIFN.Young
