module

public import FIFN.Proofs.Currents.GridIntegration
public import FIFN.Proofs.Filling.Paper

/-! # Deformation estimates for currents represented on a finer dyadic mesh -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal NNReal
namespace FIFN
open FIFN.Euclidean

/-- The mass and decomposition conclusions of Proposition 4.1 for a current
represented on a finer dyadic mesh. The constant is independent of both meshes. -/
def Intermediate.dyadicCurrentDeformation : Prop :=
  ∀ d k : ℕ, k+1 ≤ d → ∃ γ : ℝ≥0∞, γ ≠ ⊤ ∧ ∀ (h : ℝ) (n : ℕ), 0 < h →
    ∀ (R : Chain d (k+1) ℝ), integral (bdry (chainCurrent h R)) →
    ∃ (P : Chain d (k+1) ℝ) (Q : Functional d (k+1)) (X : Functional d (k+2)),
      let S := chainCurrent (2^n*h) P
      let ε := ENNReal.ofReal (2^n*h)
      integral Q ∧ normal X ∧ chainCurrent h R = S + Q + bdry X ∧
      Euclidean.mass S ≤ γ * Euclidean.mass (chainCurrent h R) ∧
      Euclidean.mass (bdry S) ≤ γ * Euclidean.mass (bdry (chainCurrent h R)) ∧
      Euclidean.mass Q ≤ γ * ε * Euclidean.mass (bdry (chainCurrent h R)) ∧
      Euclidean.mass X ≤ γ * ε * Euclidean.mass (chainCurrent h R)

private theorem rescale_mass {d p} {G : Type*} [NormedAddCommGroup G]
    (u h : ℝ) (A : Chain d p G) : mass (u*h) A = h^p * mass u A := by
  rw [mass_eq,mass_eq,mul_pow]; ring

theorem dyadicCurrentDeformation : Intermediate.dyadicCurrentDeformation := by
  intro d k hd
  let c : ℝ := 4*(2:ℝ)^d
  have hfour : (4:ℝ) ≤ c := by dsimp [c]; linarith [one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n := d)]
  have hcp : 0≤c := by linarith
  refine ⟨ENNReal.ofReal c,ENNReal.ofReal_ne_top,?_⟩
  intro h n hh R hb
  rw [chainCurrent_stokes] at hb
  obtain ⟨T,hT⟩ := integerCoefficientsOnGrid d k h hh _ hb
  obtain ⟨P,B,Q,X,he,hB,hP,hb',hq,hx⟩ := dyadic_deformation_estimates hd R T hT.symm n
  let u := (2:ℝ)^n
  have hu : 0<u := by dsimp [u]; positivity
  have mesh : 0<u*h := mul_pos hu hh
  have small {p} {G H : Type} [NormedAddCommGroup G] [NormedAddCommGroup H]
      (A : Chain d p G) (V : Chain d p H) (Hle : mass u A ≤ 4*mass 1 V) :
      mass (u*h) A ≤ c * mass h V := by
    rw [rescale_mass,show mass h V = h^p * mass 1 V by simpa using rescale_mass 1 h V]
    calc
      _ ≤ h^p * (c * mass 1 V) := mul_le_mul_of_nonneg_left
        (Hle.trans (mul_le_mul_of_nonneg_right hfour (mass_nonneg (by norm_num) V))) (pow_nonneg hh.le _)
      _ = _ := by ring
  have err {p} {G H : Type} [NormedAddCommGroup G] [NormedAddCommGroup H]
      (A : Chain d (p+1) G) (V : Chain d p H)
      (Hle : mass 1 A ≤ 4*(2^d-1)*(u-1)*mass 1 V) :
      mass h A ≤ (c*(u*h))*mass h V := by
    have Hc : 4*((2:ℝ)^d-1)*(u-1) ≤ c*u := by
      dsimp [c]; nlinarith [one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n := d)]
    have Hz := Hle.trans (mul_le_mul_of_nonneg_right Hc (mass_nonneg (by norm_num) V))
    have H := mul_le_mul_of_nonneg_left Hz (pow_nonneg hh.le (p+1))
    rw [show mass h A = h^(p+1)*mass 1 A by simpa using rescale_mass 1 h A,
      show mass h V = h^p*mass 1 V by simpa using rescale_mass 1 h V]
    exact H.trans_eq (by rw [pow_succ]; ring)
  refine ⟨P,chainCurrent h (castInt Q),chainCurrent h X,chainCurrent_integral hh.le Q,chainCurrent_normal hh.le X,?_,?_,?_,?_,?_⟩
  · have H := congrArg (chainCurrent h) he
    simpa only [chainCurrent_add,chainCurrent_subdivide_dyadic,chainCurrent_stokes] using H
  · rw [chainCurrent_mass mesh,chainCurrent_mass hh,←ENNReal.ofReal_mul hcp]
    exact ENNReal.ofReal_le_ofReal (small P R hP)
  · rw [chainCurrent_stokes,chainCurrent_stokes,hB,← hT,chainCurrent_mass mesh,chainCurrent_mass hh,
      mass_castInt,mass_castInt,←ENNReal.ofReal_mul hcp]
    exact ENNReal.ofReal_le_ofReal (small B T hb')
  · rw [chainCurrent_stokes,← hT,chainCurrent_mass hh,chainCurrent_mass hh,mass_castInt,mass_castInt,
      ←ENNReal.ofReal_mul hcp,←ENNReal.ofReal_mul (mul_nonneg hcp mesh.le)]
    exact ENNReal.ofReal_le_ofReal (err Q T hq)
  · rw [chainCurrent_mass hh,chainCurrent_mass hh,←ENNReal.ofReal_mul hcp,
      ←ENNReal.ofReal_mul (mul_nonneg hcp mesh.le)]
    exact ENNReal.ofReal_le_ofReal (err X R hx)

/-- Proposition 4.1 with the additional support estimate, for a
current already represented on the prescribed mesh. -/
theorem deformation_on_grid {d k} (ε : ℝ≥0) (P : Chain d (k+1) ℝ)
    (R : Functional d (k+1)) (hr : represents ε P R) :
    ∃ (P' Q : Functional d (k+1)) (X : Functional d (k+2)),
      represents ε P P' ∧ integral Q ∧ normal X ∧ R = P' + Q + bdry X ∧
      Euclidean.mass P' ≤ Euclidean.mass R + ε * Euclidean.mass (bdry R) ∧
      Euclidean.mass Q ≤ (ε : ℝ≥0∞) * Euclidean.mass (bdry R) ∧
      Euclidean.mass (bdry P') ≤ Euclidean.mass (bdry R) ∧
      Euclidean.mass X ≤ (ε : ℝ≥0∞) * Euclidean.mass R ∧
      support P' ∪ support Q ∪ support X ⊆ Metric.cthickening (2*d*(ε:ℝ)) (support R) := by
  refine ⟨R,0,0,hr,integral_zero,normal_zero,by simp,by simp,by simp,le_rfl,by simp,?_⟩
  simp only [support_zero,Set.union_empty]
  exact subset_closure.trans (Metric.closure_subset_cthickening _ _)

/-- Top-degree integral boundaries vanish, so both filling norms vanish. -/
theorem topDegreeFillingNorms {d} (T : Functional d d) (ht : integralBoundary T) :
    fillingNorm integral T = 0 ∧ fillingNorm normal T = 0 := by
  obtain ⟨R,_,rfl⟩ := ht
  rw [current_eq_zero_of_dimension_lt (Nat.lt_succ_self d) R,bdry_zero]
  exact ⟨fillingNorm_zero integral_zero,fillingNorm_zero normal_zero⟩

end FIFN
