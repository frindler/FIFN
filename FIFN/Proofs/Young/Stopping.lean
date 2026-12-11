module

public import FIFN.Proofs.Young.Comparison

/-! # Selection of a stopping box

Given one admissible scale, take the least such side length. In a witnessing
box minimize the natural number of residual faces. This avoids enumerating
all the cycles in the box. The density argument in Density proves that an admissible scale
exists for every sufficiently small positive threshold. -/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

variable {d p k : ℕ}

/-- The entire closed cube lies between the opposite corners x and x + R. -/
def insideBox (x : Fin d → ℤ) (R : ℕ) (Q : Cube d p) : Prop :=
  (∀ a, x a ≤ Q.base a ∧ Q.base a ≤ x a + R) ∧
  (∀ i, Q.base (Q.dir i) + 1 ≤ x (Q.dir i) + R)

def fits (x : Fin d → ℤ) (R : ℕ) (A : Chain d p (ZMod 2)) : Prop :=
  ∀ Q ∈ A.support, insideBox x R Q

theorem fits.add {x : Fin d → ℤ} {R : ℕ} {A B : Chain d p (ZMod 2)}
    (ha : fits x R A) (hb : fits x R B) : fits x R (A + B) := by
  intro Q hQ
  rcases (mem_support_add A B Q).mp hQ with h | h
  · exact ha Q h.1
  · exact hb Q h.1

def goodScale (A : Chain d (k+1) (ZMod 2)) (ε : ℝ) (R : ℕ) : Prop :=
  0 < R ∧ ∃ (x : Fin d → ℤ) (D : Chain d (k+1) (ZMod 2)),
    fits x R D ∧ boundary D = 0 ∧ ε * (R : ℝ)^(k+1) ≤ gain A D

structure Stop (A : Chain d (k+1) (ZMod 2)) (ε : ℝ)
    (x : Fin d → ℤ) (R : ℕ) (D : Chain d (k+1) (ZMod 2)) : Prop where
  positive : 0 < R
  contained : fits x R D
  closed : boundary D = 0
  large : ε * (R : ℝ)^(k+1) ≤ gain A D
  least : ∀ s, goodScale A ε s → R ≤ s
  maximal : ∀ E, fits x R E → boundary E = 0 → gain A E ≤ gain A D

variable {A D T F : Chain d (k+1) (ZMod 2)} {ε : ℝ} {x : Fin d → ℤ} {R : ℕ}

theorem exists_stop (h : ∃ R, goodScale A ε R) :
    ∃ x R D, Stop A ε x R D := by
  let R := Nat.find h
  obtain ⟨hr, x, B, hb, hc, hg⟩ : goodScale A ε R := Nat.find_spec h
  have hex : ∃ n : ℕ, ∃ E : Chain d (k+1) (ZMod 2),
      fits x R E ∧ boundary E = 0 ∧ (A + E).support.card = n :=
    ⟨_, B, hb, hc, rfl⟩
  obtain ⟨D, hd, hz, he⟩ := Nat.find_spec hex
  have hm (E) (hf : fits x R E) (hE : boundary E = 0) : gain A E ≤ gain A D := by
    have hle : (A + D).support.card ≤ (A + E).support.card := by
      rw [he]
      exact Nat.find_min' hex ⟨E, hf, hE, rfl⟩
    exact sub_le_sub_left (Nat.cast_le.mpr hle) _
  exact ⟨x, R, D, hr, hd, hz, hg.trans (hm B hb hc),
    fun _ hs => Nat.find_min' h hs, hm⟩

/-- Comparison (A) for any replacement supported in the smaller box. -/
theorem compare_below_scale {y : Fin d → ℤ} {s : ℕ}
    (hs : 0 < s) (hsmall : ¬ goodScale A ε s)
    (ht : T.support ⊆ A.support) (hu : fits y s T) (hf : fits y s F)
    (hb : boundary F = boundary T) :
    (T.support.card : ℝ) ≤ F.support.card + ε * (s : ℝ)^(k+1) := by
  apply compare_input ht
  exact le_of_not_ge (fun hg => hsmall ⟨hs, y, T + F, hu.add hf, replacement_cycle hb, hg⟩)

/-- Comparison (D) for any replacement supported in the stopping box. -/
theorem Stop.compare (h : Stop A ε x R D) (ht : T.support ⊆ D.support)
    (hf : fits x R F) (hb : boundary F = boundary T) :
    (T.support.card : ℝ) ≤ F.support.card + 2 * ((A.support ∩ T.support).card : ℝ) := by
  have hu : fits x R T := fun Q hQ => h.contained Q (ht hQ)
  apply compare_maximizer ht
  apply h.maximal _ (h.contained.add (hu.add hf))
  rw [boundary_add, h.closed, replacement_cycle hb, zero_add]

/-- Uniform cost of lifting the maximizing cycle in a least stopping box. -/
def LiftBound (d k : ℕ) (ε K : ℝ) : Prop :=
  ∀ A : Chain d (k+1) (ZMod 2), boundary A = 0 → A ≠ 0 →
    ∀ x R D, Stop A ε x R D →
      ∃ Z : Chain d (k+1) ℤ, boundary Z = 0 ∧
        mapCoeff (Int.castAddHom (ZMod 2)) Z = D ∧ mass 1 Z ≤ K * (R : ℝ)^(k+1)

/-- The two geometric bounds needed for descent, at a fixed dimension. -/
structure BoxBounds (d k : ℕ) (ε K : ℝ) : Prop where
  scale : ∀ A : Chain d (k+1) (ZMod 2), boundary A = 0 → A ≠ 0 → ∃ R, goodScale A ε R
  lift : LiftBound d k ε K

theorem BoxBounds.extraction {K : ℝ} (h : BoxBounds d k ε K)
    (hε : 0 < ε) (hK : 0 < K) : Extraction d k (K / ε) := by
  intro A ha hn
  obtain ⟨x, R, D, hs⟩ := exists_stop (h.scale A ha hn)
  obtain ⟨Z, hz, he, hm⟩ := h.lift A ha hn x R D hs
  refine ⟨Z, hz, ?_⟩
  dsimp only
  rw [he]
  have hr := hs.positive
  refine ⟨lt_of_lt_of_le (by positivity) hs.large, hm.trans ?_⟩
  calc
    _ = K / ε * (ε * (R : ℝ)^(k+1)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hs.large (by positivity)

end FIFN.Young
