module
public import FIFN.Proofs.Deformation.RadialExitFaces
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Smooth regularization of a polyhedral radial gauge

The regularization stays positive at the centre, has a Lipschitz constant
independent of its scale and coincides locally with a strictly winning face
once the scale is small enough. The latter gives exact tangential derivatives.
-/
@[expose] public section
noncomputable section
open scoped Classical NNReal Topology
open Set Filter
namespace FIFN.Euclidean

def radialPositivePart (t : ℝ) := t*Real.smoothTransition t

private theorem radialPositivePart_smooth : ContDiff ℝ (⊤:ℕ∞) radialPositivePart :=
  contDiff_id.mul Real.smoothTransition.contDiff

private theorem radialPositivePart_lipschitz : ∃ K, LipschitzWith K radialPositivePart := by
  have hd := radialPositivePart_smooth.differentiable (by simp)
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    (radialPositivePart_smooth.continuous_deriv (by simp)).continuousOn
  let C : ℝ≥0 := ⟨max 1 B,zero_le_one.trans (le_max_left ..)⟩
  refine ⟨C,lipschitzWith_of_nnnorm_deriv_le hd fun x => ?_⟩
  change ‖deriv radialPositivePart x‖ ≤ max 1 B
  by_cases hn : x < 0
  · have he : radialPositivePart =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [gt_mem_nhds hn] with u hu
      simp [radialPositivePart,Real.smoothTransition.zero_of_nonpos hu.le]
    rw [he.deriv_eq]; simp [zero_le_one.trans (le_max_left (1:ℝ) B)]
  by_cases hp : 1 < x
  · have he : radialPositivePart =ᶠ[𝓝 x] id := by
      filter_upwards [lt_mem_nhds hp] with u hu
      simp [radialPositivePart,Real.smoothTransition.one_of_one_le hu.le]
    rw [he.deriv_eq]; simp
  exact (hB x ⟨le_of_not_gt hn,le_of_not_gt hp⟩).trans (le_max_right ..)

def radialMaxStep (δ u v : ℝ) := u + δ*radialPositivePart ((v-u)/δ)

private theorem radialMaxStep_left {δ u v : ℝ} (hδ : 0 < δ) (h : v ≤ u) : radialMaxStep δ u v = u := by
  simp [radialMaxStep,radialPositivePart,Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hδ.le)]

private theorem radialMaxStep_right {δ u v : ℝ} (hδ : 0 < δ) (h : u+δ ≤ v) : radialMaxStep δ u v = v := by
  have h' : 1 ≤ (v-u)/δ := (le_div_iff₀ hδ).mpr (by linarith)
  simp [radialMaxStep,radialPositivePart,Real.smoothTransition.one_of_one_le h']
  field_simp; ring

private theorem radialMaxStep_bounds {δ u v : ℝ} (hδ : 0 < δ) :
    u ≤ radialMaxStep δ u v ∧ v-δ < radialMaxStep δ u v ∧ radialMaxStep δ u v ≤ max u v := by
  by_cases h : v ≤ u
  · rw [radialMaxStep_left hδ h]; exact ⟨le_rfl,by linarith,le_max_left ..⟩
  by_cases he : u+δ ≤ v
  · rw [radialMaxStep_right hδ he]; exact ⟨by linarith,by linarith,le_max_right ..⟩
  have hp : 0 ≤ (v-u)/δ := div_nonneg (sub_nonneg.mpr (le_of_not_ge h)) hδ.le
  have hmul : 0 ≤ radialPositivePart ((v-u)/δ) := mul_nonneg hp (Real.smoothTransition.nonneg _)
  have hb : radialPositivePart ((v-u)/δ) ≤ (v-u)/δ := mul_le_of_le_one_right hp (Real.smoothTransition.le_one _)
  unfold radialMaxStep
  refine ⟨by linarith [mul_nonneg hδ.le hmul],by linarith [mul_nonneg hδ.le hmul],?_⟩
  rw [max_eq_right (le_of_not_ge h)]
  have he' : δ*((v-u)/δ) = v-u := by field_simp
  linarith [mul_le_mul_of_nonneg_left hb hδ.le]

/-- Start at the regularization scale and add one affine face ratio at a time. -/
def smoothGauge {d} (δ : ℝ) : List (E d → ℝ) → E d → ℝ
  | [], _ => δ
  | w :: ws, x => radialMaxStep δ (smoothGauge δ ws x) (w x)

theorem smoothGauge_smooth {d} (δ : ℝ) (fs : List (E d → ℝ))
    (hf : ∀ f ∈ fs, ContDiff ℝ (⊤:ℕ∞) f) : ContDiff ℝ (⊤:ℕ∞) (smoothGauge δ fs) := by
  induction fs with
  | nil => exact contDiff_const
  | cons g gs ih =>
    have h := ih fun f h => hf f (List.mem_cons_of_mem _ h)
    exact h.add (contDiff_const.mul (radialPositivePart_smooth.comp (((hf g (by simp)).sub h).div_const δ)))

theorem smoothGauge_scale_le {d} {δ : ℝ} (hδ : 0 < δ) (fs : List (E d → ℝ)) (x : E d) :
    δ ≤ smoothGauge δ fs x := by
  induction fs with
  | nil => rfl
  | cons w ws ih => exact ih.trans (radialMaxStep_bounds hδ).1

theorem smoothGauge_face_lt {d} {δ : ℝ} (hδ : 0 < δ) {fs : List (E d → ℝ)} {w : E d → ℝ}
    (hw : w ∈ fs) (x : E d) : w x - δ < smoothGauge δ fs x := by
  induction fs with
  | nil => simp at hw
  | cons g gs ih =>
    rcases List.mem_cons.mp hw with rfl | ht
    · exact (radialMaxStep_bounds hδ).2.1
    · exact (ih ht).trans_le (radialMaxStep_bounds hδ).1

theorem smoothGauge_le {d} {δ : ℝ} (hδ : 0 < δ) {fs : List (E d → ℝ)} {x : E d} {B : ℝ}
    (hB : δ ≤ B) (hf : ∀ w ∈ fs, w x ≤ B) : smoothGauge δ fs x ≤ B := by
  induction fs with
  | nil => exact hB
  | cons w ws ih =>
    exact (radialMaxStep_bounds hδ).2.2.trans (max_le
      (ih fun _ h => hf _ (List.mem_cons_of_mem _ h)) (hf w (by simp)))

theorem smoothGauge_eq_face {d} {δ : ℝ} (hδ : 0 < δ) {fs : List (E d → ℝ)}
    {w : E d → ℝ} (hw : w ∈ fs) {x : E d} (hx : δ+δ ≤ w x)
    (hgap : ∀ v ∈ fs, v ≠ w → v x + δ ≤ w x) : smoothGauge δ fs x = w x := by
  induction fs with
  | nil => simp at hw
  | cons v vs ih =>
    by_cases h : w ∈ vs
    · change radialMaxStep δ (smoothGauge δ vs x) (v x) = _
      rw [ih h (fun g hg => hgap _ (List.mem_cons_of_mem _ hg))]
      apply radialMaxStep_left hδ
      by_cases hv : v=w
      · simp [hv]
      · linarith [hgap v (by simp) hv]
    · have he : w = v := (List.mem_cons.mp hw).resolve_right h
      subst v
      apply radialMaxStep_right hδ
      have hh := smoothGauge_le (fs := vs) (x := x) hδ (B := w x-δ) (by linarith) fun v hv =>
        le_sub_iff_add_le.mpr (hgap v (List.mem_cons_of_mem _ hv) (fun e => h (e ▸ hv)))
      linarith

/-- At every point with a positive, unique largest face value, all smooth
approximations with sufficiently small scale agree with that face on one open
neighbourhood. Values and all derivatives therefore stabilize there. -/
theorem smoothGauge_locally_eq_face {d} {fs : List (E d → ℝ)} (hc : ∀ f ∈ fs, Continuous f)
    {w : E d → ℝ} (hw : w ∈ fs) {x : E d} (hx : 0 < w x)
    (hgap : ∀ v ∈ fs, v ≠ w → v x < w x) :
    ∃ η > 0, ∀ᶠ y in 𝓝 x, ∀ δ, 0 < δ → δ ≤ η → smoothGauge δ fs y = w y := by
  have h0 : ∀ᶠ z : ℝ × E d in 𝓝 (0,x), z.1+z.1 < w z.2 :=
    (continuous_fst.add continuous_fst).continuousAt.eventually_lt ((hc w hw).comp continuous_snd).continuousAt (by simpa using hx)
  have h1 (v) (hv : v ∈ fs) : ∀ᶠ z : ℝ × E d in 𝓝 (0,x), v ≠ w → v z.2 + z.1 < w z.2 := by
    by_cases h : v=w
    · simp [h]
    · apply (((hc v hv).comp continuous_snd).add continuous_fst).continuousAt.eventually_lt
        ((hc w hw).comp continuous_snd).continuousAt (by simpa using hgap v hv h) |>.mono
      exact fun _ h' _ => h'
  have hu := (eventually_all_finset fs.toFinset).mpr fun v hv => h1 v (by simpa using hv)
  have H := h0.and hu
  rw [nhds_prod_eq] at H
  obtain ⟨I,hI,U,hU,hIU⟩ := mem_prod_iff.mp H
  obtain ⟨η,hη,hηI⟩ := Metric.mem_nhds_iff.mp hI
  refine ⟨η/2,half_pos hη,?_⟩
  filter_upwards [hU] with y hy
  intro δ hδ hδη
  have hi : δ ∈ I := hηI (by rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hδ]; linarith)
  have he := hIU (show (δ,y) ∈ I ×ˢ U from ⟨hi,hy⟩)
  exact smoothGauge_eq_face hδ hw he.1.le fun v hv hn => (he.2 v (by simpa using hv) hn).le

private theorem radialPositivePart_rescale {K : ℝ≥0} (hK : LipschitzWith K radialPositivePart) (δ : ℝ) (hδ : 0 < δ) : LipschitzWith K (fun t : ℝ => δ*radialPositivePart (t/δ)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := hK.dist_le_mul (x/δ) (y/δ)
    simp only [Real.dist_eq,←mul_sub,abs_mul,abs_of_pos hδ,←sub_div,abs_div] at h ⊢
    apply (mul_le_mul_of_nonneg_left h hδ.le).trans_eq
    field_simp

/-- The Lipschitz constant is independent of the scale. -/
theorem smoothGauge_uniform_lipschitz {d} (fs : List (E d → ℝ)) (hf : ∀ f ∈ fs, ∃ L, LipschitzWith L f) :
    ∃ B, ∀ δ, 0 < δ → LipschitzWith B (smoothGauge δ fs) := by
  obtain ⟨K,hK⟩ := radialPositivePart_lipschitz
  induction fs with
  | nil => exact ⟨0,fun _ _ => LipschitzWith.const _⟩
  | cons v vs ih =>
    obtain ⟨A,hA⟩ := ih fun _ h => hf _ (List.mem_cons_of_mem _ h)
    obtain ⟨L,hL⟩ := hf v (by simp)
    exact ⟨A+K*(L+A),fun δ hδ => (hA δ hδ).add ((radialPositivePart_rescale hK δ hδ).comp (hL.sub (hA δ hδ)))⟩

/-- One bound works for all families of a given length whose individual
Lipschitz constants have a common bound. -/
theorem smoothGauge_uniform_family (d N : ℕ) (L : ℝ≥0) :
    ∃ B : ℝ≥0, ∀ fs : List (E d → ℝ), fs.length = N →
      (∀ f ∈ fs, LipschitzWith L f) → ∀ δ, 0 < δ → LipschitzWith B (smoothGauge δ fs) := by
  obtain ⟨K,hK⟩ := radialPositivePart_lipschitz
  induction N with
  | zero =>
    refine ⟨0,?_⟩
    intro fs hn _ δ _
    have he : fs=[] := List.length_eq_zero_iff.mp hn
    subst fs; exact LipschitzWith.const _
  | succ N ih =>
    obtain ⟨A,hA⟩ := ih
    refine ⟨A+K*(L+A),?_⟩
    intro fs hn hf δ hδ
    cases fs with
    | nil => simp at hn
    | cons f fs =>
      have h := hA fs (by simpa using hn) (fun v hv => hf _ (List.mem_cons_of_mem _ hv)) δ hδ
      exact h.add ((radialPositivePart_rescale hK δ hδ).comp ((hf f (by simp)).sub h))

end FIFN.Euclidean
