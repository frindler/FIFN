module

public import FIFN.Proofs.Young.Stopping
public import FIFN.Proofs.Cubical.CoarseningBoundary

/-! # Retraction to a lattice box

Clamp vertices coordinatewise. An active interval either survives unchanged
or collapses to a vertex. In the latter case the two projected end faces
cancel. The resulting chain map fixes chains in the box and cannot increase
support cardinality. Thus both local comparisons allow arbitrary fillings.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

variable {d p k : ℕ} (x : Fin d → ℤ) (R : ℕ)

def clip (a : Fin d) (z : ℤ) : ℤ := max (x a) (min (x a + R) z)

def clipped (Q : Cube d p) : Cube d p :=
  ⟨fun a => clip x R a (Q.base a), Q.dir⟩

def kept (Q : Cube d p) (i : Fin p) : Prop :=
  x (Q.dir i) ≤ Q.base (Q.dir i) ∧ Q.base (Q.dir i) + 1 ≤ x (Q.dir i) + R

private theorem kept_face (Q : Cube d (p+1)) (i : Fin (p+1)) (b : Bool) :
    (∀ j, kept x R (Q.face i b) j) ↔ ∀ j, j ≠ i → kept x R Q j := by
  have he (j) : kept x R (Q.face i b) j ↔ kept x R Q (i.succAbove j) := by
    have hn : Q.dir (i.succAbove j) ≠ Q.dir i := fun h => Fin.succAbove_ne _ _ (Q.dir.injective h)
    simp [kept, Cube.face, hn]
  constructor
  · intro h j hj
    obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
    exact (he l).mp (h l)
  · exact fun h j => (he j).mpr (h _ (Fin.succAbove_ne i j))

private theorem clipped_face (Q : Cube d (p+1)) (i : Fin (p+1)) (b : Bool) :
    clipped x R (Q.face i b) = (clipped x R Q).face i (if kept x R Q i then b else false) := by
  refine Cube.ext ?_ rfl
  funext a
  by_cases ha : a = Q.dir i
  · subst a
    cases b <;> simp [clipped, Cube.face, clip, kept]
    split_ifs <;> omega
  · simp [clipped, Cube.face, ha]

variable {G : Type*} [AddCommGroup G]

def clampCell (Q : Cube d p) : G →+ Chain d p G :=
  if ∀ i, kept x R Q i then Finsupp.singleAddHom (clipped x R Q) else 0

def clamp : Chain d p G →+ Chain d p G := Finsupp.liftAddHom (clampCell x R)

theorem clamp_single (Q : Cube d p) (a : G) :
    clamp x R (Finsupp.single Q a) =
      if ∀ i, kept x R Q i then Finsupp.single (clipped x R Q) a else 0 := by
  change (Finsupp.single Q a).sum (fun P v => clampCell x R P v) = _
  rw [Finsupp.sum_single_index (by simp)]
  unfold clampCell
  split <;> rfl

theorem boundary_clamp (A : Chain d (p+1) G) :
    boundary (clamp x R A) = clamp x R (boundary A) := by
  induction A using Finsupp.induction_linear with
  | zero => simp [boundary]
  | add A B ha hb => simp [ha, hb]
  | single Q a =>
    rw [clamp_single, boundary_single, cellBoundary, map_sum]
    simp only [clamp_single]
    by_cases hQ : ∀ i, kept x R Q i
    · rw [ite_eq_left hQ, boundary_single, cellBoundary]
      apply Finset.sum_congr rfl
      intro u _
      rw [ite_eq_left ((kept_face x R Q u.1 u.2).mpr (fun j _ => hQ j)), clipped_face, ite_eq_left (hQ _)]
    · rw [ite_eq_right hQ, show boundary (0 : Chain d (p+1) G) = 0 by simp [boundary],
        Fintype.sum_prod_type]
      symm
      apply Finset.sum_eq_zero
      intro i _
      rw [Fintype.sum_bool]
      by_cases hi : ∀ j, j ≠ i → kept x R Q j
      · have hn : ¬ kept x R Q i := fun h => hQ (fun j => by
          by_cases e : j = i
          · exact e.symm ▸ h
          · exact hi j e)
        have hs : signed i false a = -signed i true a := by
          by_cases e : i.val % 2 = 0 <;> simp [signed, e]
        simp only [kept_face, ite_eq_left hi, clipped_face, ite_eq_right hn, hs, Finsupp.single_neg, add_neg_cancel]
      · simp [kept_face, hi]

theorem support_clamp (A : Chain d p G) :
    (clamp x R A).support ⊆
      (A.support.filter (fun Q => ∀ i, kept x R Q i)).image (clipped x R) := by
  intro F hF
  have h := Finsupp.mem_support_iff.mp hF
  change (∑ Q ∈ A.support, clampCell x R Q (A Q)) F ≠ 0 at h
  rw [Finsupp.finsetSum_apply] at h
  obtain ⟨Q,hQ,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  by_cases hk : ∀ i, kept x R Q i
  · refine Finset.mem_image.mpr ⟨Q, Finset.mem_filter.mpr ⟨hQ,hk⟩, ?_⟩
    by_contra he
    apply hn
    rw [clampCell, ite_eq_left hk]
    exact Finsupp.single_eq_of_ne' he
  · simp [clampCell, hk] at hn

theorem card_clamp (A : Chain d p G) : (clamp x R A).support.card ≤ A.support.card :=
  (Finset.card_le_card (support_clamp x R A)).trans
    (Finset.card_image_le.trans (Finset.card_filter_le _ _))

theorem fits_clamp (A : Chain d p (ZMod 2)) : fits x R (clamp x R A) := by
  intro F hF
  obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp (support_clamp x R A hF)
  constructor
  · intro a
    change x a ≤ clip x R a _ ∧ clip x R a _ ≤ x a + R
    unfold clip
    omega
  · intro i
    have h := (Finset.mem_filter.mp hQ).2 i
    unfold kept at h
    simp only [clipped, clip]
    omega

theorem clamp_fixed {A : Chain d p (ZMod 2)} (h : fits x R A) : clamp x R A = A := by
  change (∑ Q ∈ A.support, clampCell x R Q (A Q)) = _
  calc
    _ = ∑ Q ∈ A.support, Finsupp.single Q (A Q) := by
      refine Finset.sum_congr rfl fun Q hQ => ?_
      obtain ⟨hb,ht⟩ := h Q hQ
      have hk : ∀ i, kept x R Q i := fun i => ⟨(hb _).1,ht i⟩
      have he : clipped x R Q = Q := by
        refine Cube.ext ?_ rfl
        funext a
        exact (show clip x R a (Q.base a) = Q.base a by
          have := hb a
          unfold clip
          omega)
      rw [clampCell, ite_eq_left hk, he]
      rfl
    _ = A := Finsupp.sum_single _

variable {x R} {A D T F : Chain d (k+1) (ZMod 2)} {ε : ℝ}

theorem clamp_replacement (ht : fits x R T) (hb : boundary F = boundary T) :
    boundary (clamp x R F) = boundary T := by
  rw [boundary_clamp, hb, ← boundary_clamp, clamp_fixed x R ht]

/-- Comparison (A), with no restriction on the support of the competitor. -/
theorem compare_small_box (hr : 0 < R) (hs : ¬ goodScale A ε R)
    (ht : T.support ⊆ A.support) (hu : fits x R T) (hb : boundary F = boundary T) :
    (T.support.card : ℝ) ≤ F.support.card + ε * (R : ℝ)^(k+1) :=
  (compare_below_scale hr hs ht hu (fits_clamp x R F) (clamp_replacement hu hb)).trans
    (add_le_add_left (Nat.cast_le.mpr (card_clamp x R F)) _)

/-- Comparison (D), with no restriction on the support of the competitor. -/
theorem Stop.compare_any (h : Stop A ε x R D) (ht : T.support ⊆ D.support)
    (hb : boundary F = boundary T) :
    (T.support.card : ℝ) ≤ F.support.card + 2 * ((A.support ∩ T.support).card : ℝ) := by
  have hu : fits x R T := fun Q hQ => h.contained Q (ht hQ)
  exact (h.compare ht (fits_clamp x R F) (clamp_replacement hu hb)).trans
    (add_le_add_left (Nat.cast_le.mpr (card_clamp x R F)) _)

end FIFN.Young
