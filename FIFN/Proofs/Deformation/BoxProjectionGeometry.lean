module
public import FIFN.Proofs.Deformation.UnitBoxRegularity
public import FIFN.Proofs.Deformation.CubePatches

/-! # Limits of the smooth radial maps on cube interiors -/
@[expose] public section
noncomputable section
open scoped NNReal ENNReal Topology Classical
open Set Filter Metric
namespace FIFN.Euclidean

theorem mem_interior_centeredFace_iff {d} (x : E d) :
    x ∈ interior (centeredFace (0 : E d)) ↔ ∀ i, |x i| < 1 := by
  let e := PiLp.homeomorph 2 (fun _ : Fin d => ℝ)
  have he : centeredFace (0 : E d) = e ⁻¹' univ.pi (fun _ => Icc (-1:ℝ) 1) := by
    ext y
    change (∀ i, |y i + 0| ≤ 1) ↔ ∀ i ∈ (univ : Set (Fin d)), y i ∈ Icc (-1:ℝ) 1
    simp [abs_le]
  rw [he,←e.preimage_interior,interior_pi_set finite_univ]
  simp only [mem_preimage,Set.mem_pi,mem_univ,true_implies,interior_Icc,mem_Ioo,abs_lt]
  rfl

private theorem unitBoxRatio_side {d} {a : E d} (ha : ∀ i, |a i| ≤ 1/2) (x : E d) (i : Fin d) :
    (unitBoxRatio a (i,false) x ≤ 1 ↔ -1 ≤ x i) ∧ (unitBoxRatio a (i,true) x ≤ 1 ↔ x i ≤ 1) ∧
    (unitBoxRatio a (i,false) x < 1 ↔ -1 < x i) ∧ (unitBoxRatio a (i,true) x < 1 ↔ x i < 1) := by
  have h := abs_le.mp (ha i)
  simp only [unitBoxRatio,unitBoxSide,Bool.false_eq_true,ite_false,ite_true,
    div_le_iff_of_neg (show -1-a i < 0 by linarith),div_le_iff₀ (show 0 < 1-a i by linarith),
    div_lt_iff_of_neg (show -1-a i < 0 by linarith),div_lt_iff₀ (show 0 < 1-a i by linarith),one_mul]
  constructor <;> grind

theorem unitBoxStage_fixes {d} {a x : E d} (ha : ∀ i, |a i| ≤ 1/2)
    (hx : x ∉ interior (centeredFace (0:E d))) (n : ℕ) : unitBoxStage a n =ᶠ[𝓝 x] id := by
  rw [mem_interior_centeredFace_iff] at hx
  obtain ⟨i,hi⟩ := not_forall.mp hx
  have h := unitBoxRatio_side ha x i
  have hf : ∃ f, 1 ≤ unitBoxRatio a f x := by
    by_cases hl : -1 < x i
    · exact ⟨(i,true),le_of_not_gt (fun H => hi (abs_lt.mpr ⟨hl,h.2.2.2.mp H⟩))⟩
    · exact ⟨(i,false),le_of_not_gt (fun H => hl (h.2.2.1.mp H))⟩
  obtain ⟨f,hf⟩ := hf
  exact smoothFaceProjection_eq_id_near (fun w hw => by
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hw; exact unitBoxRatio_smooth a g)
    (boxScale_pos n) (unitBoxRatio_mem a f) hf

/-- At an interior point every maximizing face gives the same radial endpoint,
including points where several faces tie. -/
theorem unitBoxStage_exit {d} {a x : E d} (ha : ∀ i, |a i| ≤ 1/2)
    (hx : x ∈ interior (centeredFace (0:E d))) (hne : x ≠ a) :
    ∃ y ∈ frontier (centeredFace (0:E d)), Tendsto (fun n => unitBoxStage a n x) atTop (𝓝 y) := by
  have hi := (mem_interior_centeredFace_iff x).mp hx
  obtain ⟨i,hn⟩ : ∃ i, x i ≠ a i := by by_contra! h; exact hne (by ext i; exact h i)
  have pos : ∃ v, 0 < unitBoxRatio a v x := by
    have h := abs_le.mp (ha i)
    rcases lt_or_gt_of_ne hn with hl | hl
    · exact ⟨(i,false),div_pos_of_neg_of_neg (sub_neg.mpr hl) (by simp [unitBoxSide]; linarith)⟩
    · exact ⟨(i,true),div_pos (sub_pos.mpr hl) (by simp [unitBoxSide]; linarith)⟩
  obtain ⟨v,hv⟩ := pos
  obtain ⟨f,_,hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin d × Bool)) (fun l => unitBoxRatio a l x) ⟨v,Finset.mem_univ _⟩
  let s := unitBoxRatio a f x
  have hs : 0 < s := hv.trans_le (hmax v (Finset.mem_univ _))
  have hlt : s < 1 := by
    obtain ⟨j,b⟩ := f
    have h := unitBoxRatio_side ha x j
    cases b
    · exact h.2.2.1.mpr (abs_lt.mp (hi j)).1
    · exact h.2.2.2.mpr (abs_lt.mp (hi j)).2
  let g (n : ℕ) := smoothGauge (boxScale n) (unitBoxFaces a) x
  have ht : Tendsto boxScale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hg : Tendsto g atTop (𝓝 s) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun n => s-boxScale n) (h := fun _ => s)
      (by simpa using tendsto_const_nhds.sub ht) tendsto_const_nhds
    · exact Eventually.of_forall fun n => (smoothGauge_face_lt (boxScale_pos n) (unitBoxRatio_mem a f) x).le
    · filter_upwards [ht.eventually (gt_mem_nhds hs)] with n hn
      apply smoothGauge_le (boxScale_pos n) hn.le
      intro w hw
      obtain ⟨l,_,rfl⟩ := List.mem_map.mp hw; exact hmax l (Finset.mem_univ _)
  let y := a+s⁻¹ • (x-a)
  have hr (l) : unitBoxRatio a l y = unitBoxRatio a l x / s := by
    simp [unitBoxRatio,y,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,div_eq_mul_inv,mul_comm,mul_left_comm]
  have hy : y ∈ centeredFace (0:E d) := by
    intro i
    have H l : unitBoxRatio a l y ≤ 1 := by rw [hr,div_le_one hs]; exact hmax _ (Finset.mem_univ _)
    have h := unitBoxRatio_side ha y i
    simpa using abs_le.mpr ⟨h.1.mp (H _),h.2.1.mp (H _)⟩
  have hy' : y ∉ interior (centeredFace (0:E d)) := by
    have hf : unitBoxRatio a f y = 1 := by rw [hr]; exact div_self hs.ne'
    intro h
    obtain ⟨i,b⟩ := f
    have H := abs_lt.mp (mem_interior_centeredFace_iff y |>.mp h i)
    have H' := unitBoxRatio_side ha y i
    cases b <;> grind
  refine ⟨y,⟨subset_closure hy,hy'⟩,?_⟩
  have hv : Tendsto (fun n => g n+2*boxScale n) atTop (𝓝 s) := by simpa using hg.add (ht.const_mul 2)
  apply (tendsto_const_nhds.add ((hg.inv₀ hs.ne').smul (tendsto_const_nhds (x := x-a)))).congr'
  filter_upwards [hv.eventually (gt_mem_nhds hlt)] with n h
  change a+(g n)⁻¹ • (x-a) = a+radialCoefficient (boxScale n) (g n) • (x-a)
  have he : 1 ≤ (1-boxScale n-g n)/boxScale n := (le_div_iff₀ (boxScale_pos n)).mpr (by linarith)
  simp [radialCoefficient,Real.smoothTransition.one_of_one_le he]

end FIFN.Euclidean
