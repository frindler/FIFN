module

public import FIFN.Proofs.Young.Density
public import FIFN.Proofs.Young.BoxCount
public import FIFN.Proofs.Young.Cover

/-! # Upper density by comparison at a single radius

Fix a radius r and maximize the number of occupied cubes over all centres.
The doubled box contains at most 2^d times this maximum. Slice between r
and 2r. At a sufficiently small fixed mesh-to-radius ratio, the boundary
prism costs at most half the maximum. The remaining coarse chain has a
bounded number of cells. This gives the estimate independently at each
radius of the form M·2^n. A bounded covering extends it to all radii. -/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

variable {d k : ℕ} {A D : Chain d (k+1) (ZMod 2)} {R : ℕ} {b ε : ℝ}

/-- The radius is M times the dyadic mesh. One factor 2^d pays for
covering and the other comes from the prism bound. -/
def upperFactor (d k : ℕ) : ℕ := 4 * (2^d)^2 * (k+1)

theorem upperFactor_pos (d k : ℕ) : 0 < upperFactor d k := by
  unfold upperFactor
  positivity

/-- This count works for the terminal coarse box and the small radii. -/
def terminalCount (d k : ℕ) : ℝ := boxCount d (k+1) (8 * upperFactor d k)

private theorem terminalCount_nonneg (d k : ℕ) : 0 ≤ terminalCount d k := by
  unfold terminalCount
  positivity

/-- For fixed radius the possible counts form a nonempty bounded set of
natural numbers, even though the lattice of centres is infinite. -/
private theorem densest_ball (A : Chain d (k+1) (ZMod 2)) (r : ℕ) :
    ∃ x, ∀ y, (inBall y r A).support.card ≤ (inBall x r A).support.card := by
  let f := fun y => (inBall y r A).support.card
  have hb : BddAbove (Set.range f) := by
    refine ⟨A.support.card, ?_⟩
    rintro _ ⟨y,rfl⟩
    exact Finset.card_le_card (support_inBall_subset y r A)
  obtain ⟨x,hx⟩ := Nat.sSup_mem (Set.range_nonempty f) hb
  exact ⟨x, fun y => (le_csSup hb (Set.mem_range_self y)).trans_eq hx.symm⟩

private theorem half_cost {h m u : ℝ}
    (hs : (upperFactor d k : ℝ) * h * u ≤ 2 * ((k:ℝ)+1) * (2^d * m)) :
    (2:ℝ)^d * h * u ≤ m / 2 := by
  unfold upperFactor at hs
  push_cast at hs
  apply le_of_mul_le_mul_left _ (show 0 < 4 * (2:ℝ)^d * ((k:ℝ)+1) by positivity)
  linarith only [hs]

/-- At a centre maximizing the count at radius M·2^n there is an
intermediate slice whose prism costs at most half that count. -/
private theorem dense_slice (ha : boundary A = 0) (x : Fin d → ℤ) (n : ℕ)
    (hx : ∀ y, (inBall y (upperFactor d k * 2^n) A).support.card ≤
      (inBall x (upperFactor d k * 2^n) A).support.card) :
    let r := upperFactor d k * 2^n
    ∃ t ∈ Finset.Icc r (2*r),
      (2:ℝ)^d * 2^n * (boundary (inBall x t A)).support.card ≤
        ((inBall x r A).support.card : ℝ) / 2 := by
  let r := upperFactor d k * 2^n
  obtain ⟨t,ht,hb⟩ := exists_slice x (show r ≤ 2*r by omega) A ha
  have hs := (Nat.mul_le_mul_right (boundary (inBall x t A)).support.card
    (show r ≤ 2*r+1-r by omega)).trans hb
  have hc := ball_double_le A r x (fun y => Nat.cast_le.mpr (hx y) :
    ∀ y, ((inBall y r A).support.card : ℝ) ≤ (inBall x r A).support.card)
  refine ⟨t,ht,half_cost (k := k) ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left hc (show 0 ≤ 2 * ((k:ℝ)+1) by positivity))
  exact_mod_cast hs

/-- The cost of the coarse part is bounded just by counting cells. -/
theorem bounded_replacement (hd : k+1 ≤ d) (A : Chain d (k+1) (ZMod 2))
    (x : Fin d → ℤ) (t L n : ℕ) (ht : t ≤ L * 2^n) :
    ∃ F : Chain d (k+1) (ZMod 2), boundary F = boundary (inBall x t A) ∧
      (F.support.card : ℝ) ≤ (2:ℝ)^d * 2^n * (boundary (inBall x t A)).support.card +
        ((2:ℝ)^n)^(k+1) * boxCount d (k+1) L := by
  obtain ⟨σ,F,hb,hf⟩ := coarse_replacement hd (inBall x t A) n
  refine ⟨F,hb,hf.trans ?_⟩
  have hc := iter_ball_card A x t L n ht σ
  gcongr

/-- The comparison is needed only up to twice the radius, at all centres. -/
theorem upper_at_mesh (hd : k+1 ≤ d) (ha : boundary A = 0) (hb : 0 ≤ b) (n : ℕ)
    (hc : ∀ x, Compares A x (2 * (upperFactor d k * 2^n)) b) (y : Fin d → ℤ) :
    let r := upperFactor d k * 2^n
    ((inBall y r A).support.card : ℝ) ≤
      2 * (terminalCount d k + b * 4^(k+1)) * (r:ℝ)^(k+1) := by
  let r := upperFactor d k * 2^n
  have hp := upperFactor_pos d k
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨x,hx⟩ := densest_ball A r
  obtain ⟨t,ht,hs⟩ := dense_slice ha x n hx
  obtain ⟨hl,hu⟩ : r ≤ t ∧ t ≤ 2*r := Finset.mem_Icc.mp ht
  obtain ⟨F,hF,hcost⟩ := bounded_replacement hd A x t (8 * upperFactor d k) n
    (by rw [mul_assoc]; unfold r at hu; omega)
  have hcomp := hc x t (hr.trans_le hl) hu F hF
  have hsub : ((inBall x r A).support.card : ℝ) ≤ (inBall x t A).support.card :=
    Nat.cast_le.mpr (Finset.card_le_card (inBall_mono x hl A))
  have hmesh : (2:ℝ)^n ≤ r := by
    exact_mod_cast (show 2^n ≤ r from Nat.le_mul_of_pos_left _ hp)
  have hrad : 2 * (t:ℝ) ≤ 4 * (r:ℝ) := by
    have ht' : (t:ℝ) ≤ 2 * (r:ℝ) := by exact_mod_cast hu
    linarith
  have hterm := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hmesh (k+1))
    (terminalCount_nonneg d k)
  have herr := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrad (k+1)) hb
  rw [mul_pow (4:ℝ)] at herr
  change (F.support.card : ℝ) ≤ _ + _ * terminalCount d k at hcost
  change _ ≤ ((inBall x r A).support.card : ℝ) / 2 at hs
  refine (Nat.cast_le.mpr (hx y)).trans ?_
  change ((inBall x r A).support.card : ℝ) ≤
    2 * (terminalCount d k + b * 4^(k+1)) * (r:ℝ)^(k+1)
  linarith only [hs,hcost,hcomp,hsub,hterm,herr]

/-- An explicit dimensional constant, affine in the comparison error. -/
def upperConstant (d k : ℕ) (b : ℝ) : ℝ :=
  1 + terminalCount d k + ((2:ℝ)^d)^4 * (2 * (terminalCount d k + b * 4^(k+1)))

theorem upperConstant_pos (d k : ℕ) (hb : 0 ≤ b) : 0 < upperConstant d k b := by
  have := terminalCount_nonneg d k
  unfold upperConstant
  positivity

/-- The usual bound C(d,k)·(1+b) follows from the explicit affine bound. -/
theorem upperConstant_le (d k : ℕ) (hb : 0 ≤ b) :
    upperConstant d k b ≤ upperConstant d k 1 * (1+b) := by
  have := terminalCount_nonneg d k
  apply sub_nonneg.mp
  unfold upperConstant
  ring_nf
  positivity

private theorem choose_mesh {M r : ℕ} (hm : 0 < M) (hr : 8*M ≤ r) :
    ∃ n : ℕ, 4 * (M * 2^n) < r ∧ r ≤ 2^4 * (M * 2^n) := by
  have hp : 0 < 8*M := by positivity
  have h : 1 ≤ r / (8*M) := (Nat.le_div_iff_mul_le hp).mpr (by simpa)
  obtain ⟨n,hl,hu⟩ := exists_nat_pow_near h one_lt_two
  rw [Nat.le_div_iff_mul_le hp, show 2^n * (8*M) = 8 * (M * 2^n) by ring] at hl
  rw [Nat.div_lt_iff_lt_mul hp, show 2^(n+1) * (8*M) = 2^4 * (M * 2^n) by ring] at hu
  have : 0 < M * 2^n := by positivity
  exact ⟨n,by omega,hu.le⟩

/-- Uniform upper density through R. Comparisons are needed only for
strictly smaller box sides. A cover by four successive doublings handles
the endpoint and the gaps between the mesh radii. -/
theorem density_upper (ha : boundary A = 0) (hb : 0 ≤ b)
    (hc : ∀ x s, 2*s < R → Compares A x s b)
    (x : Fin d → ℤ) {r : ℕ} (hr : 0 < r) (hle : r ≤ R) :
    ((inBall x r A).support.card : ℝ) ≤ upperConstant d k b * (r:ℝ)^(k+1) := by
  have hn := terminalCount_nonneg d k
  have hp := upperConstant_pos d k hb
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  by_cases hsmall : r < 8 * upperFactor d k
  · have hc' : ((inBall x r A).support.card : ℝ) ≤ terminalCount d k :=
      Nat.cast_le.mpr (ball_card A x r _ hsmall.le)
    apply hc'.trans
    apply le_trans _ (le_mul_of_one_le_right hp.le (one_le_pow₀ hr'))
    unfold upperConstant
    exact (le_add_of_nonneg_left zero_le_one).trans (le_add_of_nonneg_right (by positivity))
  by_cases hz : A = 0
  · subst A
    simpa [inBall] using (show 0 ≤ upperConstant d k b * (r:ℝ)^(k+1) by positivity)
  obtain ⟨Q,_⟩ := Finsupp.support_nonempty_iff.mpr hz
  have hd : k+1 ≤ d := by simpa using Fintype.card_le_of_injective Q.dir Q.dir.injective
  obtain ⟨n,hs,hu⟩ := choose_mesh (upperFactor_pos d k) (le_of_not_gt hsmall)
  let s := upperFactor d k * 2^n
  have hs' : (s:ℝ) ≤ r := by exact_mod_cast (show s ≤ r by unfold s; omega)
  have hcomp : ∀ y, Compares A y (2*s) b := fun y => hc y _ (by unfold s; omega)
  have hcov := ball_expand_le A s 4 x (upper_at_mesh hd ha hb n hcomp)
  apply (Nat.cast_le.mpr (Finset.card_le_card (inBall_mono x hu A))).trans
  apply hcov.trans
  rw [← mul_assoc]
  apply mul_le_mul _ (pow_le_pow_left₀ (by positivity) hs' _) (by positivity) hp.le
  exact le_add_of_nonneg_left (by positivity)

/-- The stopping threshold can be made smaller without changing either
upper bound. The input uses comparison constant one. -/
def inputUpper (d k : ℕ) := upperConstant d k 1

def selectedUpper (d k : ℕ) := upperConstant d k (2 * inputUpper d k)

theorem inputUpper_pos (d k : ℕ) : 0 < inputUpper d k := upperConstant_pos d k zero_le_one

theorem selectedUpper_pos (d k : ℕ) : 0 < selectedUpper d k :=
  upperConstant_pos d k (mul_nonneg (by norm_num) (inputUpper_pos d k).le)

variable {y : Fin d → ℤ}

theorem Stop.input_upper (h : Stop A ε y R D) (ha : boundary A = 0) (he : ε ≤ 1)
    (x : Fin d → ℤ) {r : ℕ} (hr : 0 < r) (hle : r ≤ R) :
    ((inBall x r A).support.card : ℝ) ≤ inputUpper d k * (r:ℝ)^(k+1) := by
  refine density_upper ha zero_le_one ?_ x hr hle
  intro z s hs t ht hts F hf
  have hc := compares_of_no_stop (A := A) (ε := ε) (r := s) z
    (fun u hu hg => (not_le_of_gt (hu.trans_lt hs)) (h.least u hg))
  exact (hc t ht hts F hf).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right he (by positivity)))

theorem Stop.selected_upper (h : Stop A ε y R D) (ha : boundary A = 0) (he : ε ≤ 1)
    (x : Fin d → ℤ) {r : ℕ} (hr : 0 < r) (hle : r ≤ R) :
    ((inBall x r D).support.card : ℝ) ≤ selectedUpper d k * (r:ℝ)^(k+1) := by
  have hp := inputUpper_pos d k
  refine density_upper h.closed (show 0 ≤ 2 * inputUpper d k by positivity) ?_ x hr hle
  intro z s hs t ht hts F hf
  apply (h.compare_ball z t hf).trans
  apply add_le_add le_rfl
  calc
    _ ≤ 2 * (inputUpper d k * (t:ℝ)^(k+1)) :=
      mul_le_mul_of_nonneg_left (h.input_upper ha he z ht (by omega)) (by norm_num)
    _ ≤ _ := by
      rw [← mul_assoc]
      gcongr
      linarith

theorem stopThreshold_le_one (d k : ℕ) : stopThreshold d k ≤ 1 := by
  have hm : (1:ℝ) ≤ radiusFactor d k := by exact_mod_cast radiusFactor_pos d k
  have hp := one_le_pow₀ (n := k+1) (show (1:ℝ) ≤ 4 * radiusFactor d k by linarith)
  unfold stopThreshold
  exact div_le_one_of_le₀ (by linarith) (by positivity)

/-- Both estimates extend to any fixed multiple of the stopping scale by
choosing n with that multiple at most 2^n. -/
theorem Stop.upper_expanded (h : Stop A ε y R D) (ha : boundary A = 0) (he : ε ≤ 1)
    (x : Fin d → ℤ) {r : ℕ} (hr : 0 < r) (hle : r ≤ R) (n : ℕ) :
    ((inBall x (2^n*r) A).support.card : ℝ) ≤
        ((2:ℝ)^d)^n * (inputUpper d k * (r:ℝ)^(k+1)) ∧
    ((inBall x (2^n*r) D).support.card : ℝ) ≤
        ((2:ℝ)^d)^n * (selectedUpper d k * (r:ℝ)^(k+1)) :=
  ⟨ball_expand_le A r n x (fun z => h.input_upper ha he z hr hle),
   ball_expand_le D r n x (fun z => h.selected_upper ha he z hr hle)⟩

/-- In particular the entire selected cycle has the right order of mass. -/
theorem Stop.selected_card (h : Stop A ε y R D) (ha : boundary A = 0) (he : ε ≤ 1) :
    (D.support.card : ℝ) ≤ selectedUpper d k * (R:ℝ)^(k+1) := by
  have hs : D.support ⊆ (inBall y R D).support := by
    intro Q hQ
    obtain ⟨hb,ht⟩ := h.contained Q hQ
    rw [inBall, Finsupp.support_filter, Finset.mem_filter, entryRadius_le_iff]
    refine ⟨hQ, fun a => ?_, fun i => ?_⟩
    · have := hb a
      omega
    · have := ht i
      omega
  exact (Nat.cast_le.mpr (Finset.card_le_card hs)).trans (h.selected_upper ha he y h.positive le_rfl)

/-- The set S of distinct lower corners, counting a shared corner only once. -/
def cornerSet (A D : Chain d (k+1) (ZMod 2)) : Finset (Fin d → ℤ) :=
  A.support.image Cube.base ∪ D.support.image Cube.base

/-- Closed sup-norm ball on lattice vertices. -/
def nearVertex (x : Fin d → ℤ) (r : ℕ) (z : Fin d → ℤ) : Prop :=
  ∀ a, x a - z a ≤ r ∧ z a - x a ≤ r

private theorem corners_subset (A : Chain d (k+1) (ZMod 2)) (x : Fin d → ℤ)
    {r : ℕ} (hr : 0 < r) :
    (A.support.image Cube.base).filter (nearVertex x r) ⊆
      (inBall x (2*r) A).support.image Cube.base := by
  intro z hz
  obtain ⟨hm,hn⟩ := Finset.mem_filter.mp hz
  obtain ⟨Q,hQ,rfl⟩ := Finset.mem_image.mp hm
  refine Finset.mem_image.mpr ⟨Q, ?_, rfl⟩
  rw [inBall, Finsupp.support_filter, Finset.mem_filter, entryRadius_le_iff]
  refine ⟨hQ, fun a => ?_, fun i => ?_⟩
  · have := hn a
    omega
  · have := hn (Q.dir i)
    omega

def cornerUpper (d k : ℕ) : ℝ := 2^d * (inputUpper d k + selectedUpper d k)

theorem cornerUpper_pos (d k : ℕ) : 0 < cornerUpper d k :=
  mul_pos (by positivity) (add_pos (inputUpper_pos d k) (selectedUpper_pos d k))

/-- The enlarged ball can extend beyond the stopping scale. One extra
doubling includes every cube with a lower corner in the ball. -/
theorem Stop.corner_expanded (h : Stop A ε y R D) (ha : boundary A = 0) (he : ε ≤ 1)
    (x : Fin d → ℤ) {r : ℕ} (hr : 0 < r) (hle : r ≤ R) (n : ℕ) :
    (((cornerSet A D).filter (nearVertex x (2^n*r))).card : ℝ) ≤
      ((2:ℝ)^d)^n * cornerUpper d k * (r:ℝ)^(k+1) := by
  obtain ⟨hA,hD⟩ := h.upper_expanded ha he x hr hle (n+1)
  rw [pow_succ' (2:ℕ), mul_assoc] at hA hD
  have aux (Z : Chain d (k+1) (ZMod 2)) :
      ((Z.support.image Cube.base).filter (nearVertex x (2^n*r))).card ≤
        (inBall x (2*(2^n*r)) Z).support.card :=
    (Finset.card_le_card (corners_subset Z x (by positivity))).trans Finset.card_image_le
  rw [cornerSet, Finset.filter_union]
  have hc := (Finset.card_union_le _ _).trans (Nat.add_le_add (aux A) (aux D))
  apply (Nat.cast_le.mpr hc).trans
  rw [Nat.cast_add]
  exact (add_le_add hA hD).trans_eq (by unfold cornerUpper; ring)

/-- The upper bound in (G). This counts points of S in a ball, including
corners whose incident cubes extend past the boundary of that ball. -/
theorem Stop.corner_upper (h : Stop A ε y R D) (ha : boundary A = 0) (he : ε ≤ 1)
    (x : Fin d → ℤ) {r : ℕ} (hr : 0 < r) (hle : r ≤ R) :
    (((cornerSet A D).filter (nearVertex x r)).card : ℝ) ≤
      cornerUpper d k * (r:ℝ)^(k+1) := by
  simpa using h.corner_expanded ha he x hr hle 0

/-- One constant works simultaneously for the selected mass, both local
support counts and the distinct lower corners, uniformly in the threshold. -/
theorem uniform_upper_density (d k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : ℝ), ε ≤ 1 →
    ∀ (A D : Chain d (k+1) (ZMod 2)) (y : Fin d → ℤ) (R : ℕ),
    boundary A = 0 → Stop A ε y R D →
      (D.support.card : ℝ) ≤ C * (R:ℝ)^(k+1) ∧
      ∀ (x : Fin d → ℤ) (r : ℕ), 0 < r → r ≤ R →
        ((inBall x r A).support.card : ℝ) ≤ C * (r:ℝ)^(k+1) ∧
        ((inBall x r D).support.card : ℝ) ≤ C * (r:ℝ)^(k+1) ∧
        (((cornerSet A D).filter (nearVertex x r)).card : ℝ) ≤ C * (r:ℝ)^(k+1) := by
  have ha := inputUpper_pos d k
  have hd := selectedUpper_pos d k
  have hs := cornerUpper_pos d k
  let C := inputUpper d k + selectedUpper d k + cornerUpper d k
  have a : inputUpper d k ≤ C := by unfold C; linarith
  have b : selectedUpper d k ≤ C := by unfold C; linarith
  have c : cornerUpper d k ≤ C := by unfold C; linarith
  refine ⟨C,ha.trans_le a,?_⟩
  intro ε hε A D y R hb h
  refine ⟨(h.selected_card hb hε).trans (mul_le_mul_of_nonneg_right b (by positivity)),?_⟩
  intro x r hr hl
  exact ⟨(h.input_upper hb hε x hr hl).trans (mul_le_mul_of_nonneg_right a (by positivity)),
    (h.selected_upper hb hε x hr hl).trans (mul_le_mul_of_nonneg_right b (by positivity)),
    (h.corner_upper hb hε x hr hl).trans (mul_le_mul_of_nonneg_right c (by positivity))⟩

end FIFN.Young
