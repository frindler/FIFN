module

public import FIFN.Proofs.Young.Fibres

/-! # Fixing only the transverse shifts

For each direction, first add the coefficients in each column modulo two.
Snap its transverse coordinates to multiples of the mesh, which coarsen
to the same indices under *every* history. We may now use the existing
mean support estimate on these columns by resampling the parallel shifts.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

variable {d p n : ℕ}

def axes (J : Fin p ↪o Fin d) : Finset (Fin d) := Finset.univ.image J

theorem mem_axes (J : Fin p ↪o Fin d) (i : Fin p) : J i ∈ axes J :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

def parallelPart (J : Fin p ↪o Fin d) (T : Chain d p (ZMod 2)) : Chain d p (ZMod 2) :=
  T.filter (fun Q => Q.dir = J)

/-- Keep the parallel coordinates and choose one representative of each
transverse block. -/
def snap (σ : Fin n → Shift d) (J : Fin p ↪o Fin d) (Q : Cube d p) : Cube d p :=
  ⟨fun a => if a ∈ axes J then Q.base a else (2:ℤ)^n * idx σ a (Q.base a), Q.dir⟩

/-- Its support counts the odd columns, over all transverse blocks. -/
def compressed (σ : Fin n → Shift d) (J : Fin p ↪o Fin d)
    (T : Chain d p (ZMod 2)) : Chain d p (ZMod 2) :=
  Finsupp.mapDomain (snap σ J) (parallelPart J T)

/-- Take transverse shifts from σ and parallel shifts from τ. -/
private def mix (J : Fin p ↪o Fin d) (σ τ : Fin n → Shift d) : Fin n → Shift d :=
  fun i a => if a ∈ axes J then τ i a else σ i a

/-- Swapping the parallel coordinates of two histories preserves their joint law. -/
private theorem average_mix (J : Fin p ↪o Fin d) (f : (Fin n → Shift d) → ℝ) :
    average f = average (fun σ => average (fun τ => f (mix J σ τ))) := by
  let swap := fun x : (Fin n → Shift d) × (Fin n → Shift d) =>
    (mix J x.1 x.2, mix J x.2 x.1)
  have inv : Function.Involutive swap := by
    intro x
    apply Prod.ext <;> funext i a <;> by_cases h : a ∈ axes J <;> simp [swap, mix, h]
  have hs := Equiv.sum_comp inv.toPerm (fun x => f x.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hs
  calc
    _ = average (fun σ => average (fun _ : Fin n → Shift d => f σ)) := by
      simp_rw [average_const]
    _ = _ := by
      simp only [average, ← Finset.sum_div]
      congr 2
      exact hs.symm

private theorem mixed_single (J : Fin p ↪o Fin d) (σ τ : Fin n → Shift d)
    (Q : Cube d p) (hQ : Q.dir = J) (v : ZMod 2) :
    iterCoarsen (Finsupp.single Q v) n (mix J σ τ) =
      iterCoarsen (Finsupp.single (snap σ J Q) v) n τ := by
  have ha (a : Fin d) (h : a ∈ axes J) (z : ℤ) :
      idx (mix J σ τ) a z = idx τ a z := idx_congr (fun i => ite_eq_left h) z
  have ht : target (mix J σ τ) Q = target τ (snap σ J Q) := by
    unfold target snap
    congr 1
    funext a
    by_cases h : a ∈ axes J
    · simp only [ite_eq_left h, ha a h]
    · simp only [ite_eq_right h, idx_rep]
      exact idx_congr (fun i => ite_eq_right h) _
  have hl : live (mix J σ τ) Q ↔ live τ (snap σ J Q) := by
    unfold live snap
    apply forall_congr'
    intro i
    have h : Q.dir i ∈ axes J := hQ.symm ▸ mem_axes J i
    simp only [ite_eq_left h, ha _ h]
  rw [iter_single, iter_single, ht, if_congr hl rfl rfl]

private theorem mixed_iter (J : Fin p ↪o Fin d) (σ τ : Fin n → Shift d)
    (T : Chain d p (ZMod 2)) :
    parallelPart J (iterCoarsen T n (mix J σ τ)) = iterCoarsen (compressed σ J T) n τ := by
  unfold compressed parallelPart
  induction T using Finsupp.induction_linear with
  | zero => simp only [iter_zero, Finsupp.filter_zero, Finsupp.mapDomain_zero]
  | add A B ha hb =>
    rw [iter_add, Finsupp.filter_add, ha, hb, Finsupp.filter_add, Finsupp.mapDomain_add, iter_add]
  | single Q v =>
    by_cases h : Q.dir = J
    · rw [Finsupp.filter_single_of_pos (fun P : Cube d p => P.dir = J) h,
        Finsupp.mapDomain_single, ← mixed_single J σ τ Q h, iter_single]
      split
      · exact Finsupp.filter_single_of_pos (fun P : Cube d p => P.dir = J) h
      · exact Finsupp.filter_zero _
    · rw [Finsupp.filter_single_of_neg (fun P : Cube d p => P.dir = J) h,
        Finsupp.mapDomain_zero, iter_zero, iter_single]
      split
      · exact Finsupp.filter_single_of_neg (fun P : Cube d p => P.dir = J) h
      · exact Finsupp.filter_zero _

/-- Mean coarse mass in direction J is bounded by the mean number of odd
columns. The original support estimate supplies the entire mesh factor. -/
theorem mean_parallel_le (hd : p ≤ d) (T : Chain d p (ZMod 2)) (n : ℕ)
    (J : Fin p ↪o Fin d) :
    average (fun τ : Fin n → Shift d =>
      ((2:ℝ)^n)^p * ((parallelPart J (iterCoarsen T n τ)).support.card : ℝ)) ≤
    average (fun σ : Fin n → Shift d => ((compressed σ J T).support.card : ℝ)) := by
  rw [average_mix J]
  apply average_mono
  intro σ
  simp_rw [mixed_iter, average_mul]
  rw [← pow_mul, Nat.mul_comm n p, pow_mul]
  exact (le_div_iff₀' (by positivity)).mp (avg_support_iter hd (compressed σ J T) n)

def directionLower (d k : ℕ) : ℝ :=
  densityConstant d k / (4 * ((Fintype.card (Fin (k+1) ↪o Fin d) : ℝ) + 1))

theorem directionLower_pos (d k : ℕ) : 0 < directionLower d k :=
  div_pos (densityConstant_pos d k) (by positivity)

/-- Split the mass by direction, then apply the mixed shift estimate
in each direction separately. -/
private theorem mean_le_sum_columns {d p : ℕ} (hd : p ≤ d)
    (T : Chain d p (ZMod 2)) (n : ℕ) :
    average (fun σ : Fin n → Shift d =>
      ((2:ℝ)^n)^p * ((iterCoarsen T n σ).support.card : ℝ)) ≤
    ∑ J : Fin p ↪o Fin d, average (fun σ : Fin n → Shift d =>
      ((compressed σ J T).support.card : ℝ)) := by
  have split_card (A : Chain d p (ZMod 2)) :
      A.support.card = ∑ J : Fin p ↪o Fin d, (parallelPart J A).support.card := by
    exact Finset.card_eq_sum_card_fiberwise (f := Cube.dir) (fun _ _ => Finset.mem_univ _)
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun J _ => mean_parallel_le hd T n J)
  simp only [split_card (iterCoarsen T n _), Nat.cast_sum, Finset.mul_sum, average, Finset.sum_div]
  exact Finset.sum_comm

/-- The finitely many directions share the mean surviving mass. One
fixed direction therefore has many odd columns on average. -/
theorem SurvivingPatch.direction {d k r n : ℕ} {T : Chain d (k+1) (ZMod 2)} {C : ℝ}
    (h : SurvivingPatch T r n C) :
    ∃ J : Fin (k+1) ↪o Fin d, directionLower d k * (r:ℝ)^(k+1) ≤
      average (fun σ : Fin n → Shift d => ((compressed σ J T).support.card : ℝ)) := by
  have hp : 0 < directionLower d k * (r:ℝ)^(k+1) :=
    mul_pos (directionLower_pos d k) (pow_pos (Nat.cast_pos.mpr h.positive) _)
  by_contra! small
  have hs := h.survives.trans (mean_le_sum_columns h.dim T n)
  have hu := hs.trans (Finset.sum_le_card_nsmul _ _ _ (fun J _ => (small J).le))
  rw [Finset.card_univ, nsmul_eq_mul] at hu
  have bad := hu.trans_lt (mul_lt_mul_of_pos_right (lt_add_one _) hp)
  unfold directionLower at bad
  field_simp at bad
  linarith

end FIFN.Young
