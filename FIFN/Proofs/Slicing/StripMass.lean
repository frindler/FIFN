module

public import FIFN.Proofs.Slicing.SliceKernel

/-! # Total mass tested in disjoint time strips -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal Topology
open MeasureTheory Set Filter
namespace FIFN.Euclidean

def stripCenter (n i : ℕ) : ℝ := (i:ℝ)/((n:ℝ)+1)

def stripCurrent {d k} (S : Functional (d+1) (k+1)) (n i : ℕ) : Functional d k :=
  let A : Test d k →ₗ[ℝ] Test (d+1) (k+1) :=
    { toFun := stripTest (stripCenter n i) n
      map_add' := fun ω η => by apply Subtype.ext; funext x; simp [stripTest,map_add,smul_add]
      map_smul' := fun c ω => by
        apply Subtype.ext; funext x
        change _ • timeWedge d k (c • _) = c • _
        rw [map_smul,smul_comm]
        rfl }
  S.comp A

abbrev UnitTest (d k : ℕ) := {ω : Test d k // ∀ x, ‖ω.val x‖≤1}
instance {d k} : Nonempty (UnitTest d k) := ⟨⟨0,fun _ => by change ‖(0 : Covector d k)‖ ≤ 1; simp⟩⟩

theorem mass_eq_iSup_unit {d k} (T : Functional d k) :
    mass T = ⨆ ω : UnitTest d k, ENNReal.ofReal |T ω.val| := by
  apply le_antisymm
  · exact iSup_le fun ω => iSup_le fun h => le_iSup_of_le (⟨ω,h⟩ : UnitTest d k) le_rfl
  exact iSup_le fun ω => eval_le_mass T ω.val ω.property

private theorem finite_mass_bound {α β : Type*} [Nonempty β] (s : Finset α) (f : α → β → ℝ≥0∞)
    (C : ℝ≥0∞) (h : ∀ g : α → β, ∑ i ∈ s, f i (g i) ≤ C) : ∑ i ∈ s, ⨆ b, f i b ≤ C := by
  classical
  suffices hh : ∀ (s : Finset α) (c : ℝ≥0∞), (∀ g : α → β, c + ∑ i ∈ s, f i (g i) ≤ C) →
      c + ∑ i ∈ s, ⨆ b, f i b ≤ C by simpa using hh s 0 (by simpa using h)
  intro u
  induction u using Finset.induction_on with
  | empty => intro c h; simpa using h (fun _ => Classical.choice ‹Nonempty β›)
  | @insert i u hi ih =>
    intro c h
    rw [Finset.sum_insert hi,←add_assoc,ENNReal.add_iSup,ENNReal.iSup_add]
    apply iSup_le
    intro b
    apply ih
    intro g
    have H := h (Function.update g i b)
    rw [Finset.sum_insert hi,Function.update_self,←add_assoc] at H
    convert! H using 2
    exact Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]

theorem strip_mass_sum {d k} {S : Functional (d+1) (k+1)} (hS : mass S ≠ ⊤) (n : ℕ) (s : Finset ℕ)
    (B : ℝ) (hB : ∀ x, ‖transitionDensity x‖≤B) :
    ∑ i ∈ s, mass (stripCurrent S n i) ≤ ENNReal.ofReal ((mass S).toReal * (((n:ℝ)+1)*B*‖timeWedge d k‖)) := by
  simp_rw [mass_eq_iSup_unit (stripCurrent S n _)]
  apply finite_mass_bound
  intro forms
  let η (i) := stripTest (stripCenter n i) n (forms i).val
  let sign (i) : ℝ := if 0 ≤ S (η i) then 1 else -1
  let Ω := ∑ i ∈ s, sign i • η i
  have hev : S Ω = ∑ i ∈ s, |S (η i)| := by
    simp only [Ω,map_sum,map_smul,smul_eq_mul]
    apply Finset.sum_congr rfl; intro i _
    by_cases h : 0 ≤ S (η i) <;> simp [sign,h,abs_of_nonneg,abs_of_neg (lt_of_not_ge ‹_›)]
  have hB0 := (norm_nonneg _).trans (hB 0)
  have hN : 0 < (n:ℝ)+1 := by positivity
  let N : ℝ := (n:ℝ)+1
  have hpoint (z : E (d+1)) : ‖Ω.val z‖ ≤ N*B*‖timeWedge d k‖ := by
    let b (i : ℕ) := transitionDensity ((i:ℝ)-N*z 0)
    have harg (i) : N*(stripCenter n i-z 0) = (i:ℝ)-N*z 0 := by
      dsimp [stripCenter,N]; field_simp
    have hval (i) : (η i).val z = (N*b i) • timeWedge d k ((forms i).val.val (spaceProj d z)) := by
      change (N*transitionDensity (N*(_-z 0))) • _ = _
      rw [harg]
    have hpos {i} (hi : b i ≠ 0) : 0 < (i:ℝ)-N*z 0 ∧ (i:ℝ)-N*z 0 < 1 :=
      ⟨lt_of_not_ge (fun h => hi (transitionDensity_zero_left h)),lt_of_not_ge (fun h => hi (transitionDensity_zero_right h))⟩
    have hu {i j} (hi : b i ≠ 0) (hj : b j ≠ 0) : i=j := by
      obtain ⟨h1,h2⟩ := hpos hi
      obtain ⟨h3,h4⟩ := hpos hj
      have hi' : i < j+1 := by exact_mod_cast (show (i:ℝ)<(j:ℝ)+1 by linarith)
      have hj' : j < i+1 := by exact_mod_cast (show (j:ℝ)<(i:ℝ)+1 by linarith)
      omega
    have hΩ : Ω.val z = ∑ i ∈ s, sign i • (η i).val z := by simp [Ω,Finset.sum_apply]
    rw [hΩ]
    by_cases hex : ∃ i∈s, b i ≠ 0
    · obtain ⟨i,hi,hbi⟩ := hex
      rw [Finset.sum_eq_single_of_mem i hi (fun j _ hji => by rw [hval,show b j=0 from by_contra (fun hj => hji (hu hj hbi)),mul_zero,zero_smul,smul_zero]),hval,norm_smul,norm_smul]
      have hs : ‖sign i‖=1 := by by_cases h : 0≤S (η i) <;> simp [sign,h]
      rw [hs,one_mul,norm_mul,Real.norm_of_nonneg hN.le]
      apply mul_le_mul (mul_le_mul_of_nonneg_left (hB _) hN.le) _ (norm_nonneg _) (mul_nonneg hN.le hB0)
      exact (timeWedge_bound _).trans (mul_le_of_le_one_right (timeWedge d k).opNorm_nonneg ((forms i).property _))
    · rw [Finset.sum_eq_zero (fun i hi => by rw [hval,show b i=0 from by_contra (fun h => hex ⟨i,hi,h⟩),mul_zero,zero_smul,smul_zero]),norm_zero]
      positivity
  rw [←ENNReal.ofReal_sum_of_nonneg (fun i _ => abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  change ∑ i ∈ s, |S (η i)| ≤ _
  rw [←hev]
  exact (le_abs_self _).trans (abs_eval_le hS Ω (by positivity) hpoint)

end FIFN.Euclidean
