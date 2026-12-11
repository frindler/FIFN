module
public import FIFN.Proofs.Deformation.UnitBoxDeformation
public import FIFN.Proofs.Deformation.StableDeformationCharts

/-! # Almost-everywhere stabilization of the maps on a box

One centre works for every chart measure. Inside the box each regular point
has one exit face, and outside its interior the stages locally fix each point.
-/
@[expose] public section
noncomputable section
open scoped BigOperators Classical NNReal ENNReal Topology
open Set Filter MeasureTheory
namespace FIFN.Euclidean

def boxScale (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem boxScale_pos (n : ℕ) : 0 < boxScale n := by unfold boxScale; positivity

def unitBoxStage {d} (a : E d) (n : ℕ) := smoothFaceProjection a (unitBoxFaces a) (boxScale n)

theorem unitBoxStage_smooth {d} (a : E d) (n : ℕ) : ContDiff ℝ (⊤:ℕ∞) (unitBoxStage a n) := by
  apply smoothFaceProjection_smooth _ _ _ (boxScale_pos n)
  intro w hw
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp hw
  exact unitBoxRatio_smooth a f

private theorem stable_at_exterior {d} {a x : E d} {f : Fin d × Bool} (h : 1 ≤ unitBoxRatio a f x) :
    x ∈ stableDeformationSet (unitBoxStage a) 0 := by
  have H n : unitBoxStage a n =ᶠ[𝓝 x] id := smoothFaceProjection_eq_id_near (fun w hw => by
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hw; exact unitBoxRatio_smooth a g)
      (boxScale_pos n) (unitBoxRatio_mem a f) h
  exact mem_iInter.mpr fun n => mem_iInter.mpr fun _ => mem_interior_iff_mem_nhds.mpr ((H n).trans (H 0).symm)

private theorem stable_at_face {d} {a x : E d} {f : Fin d × Bool} (h : unitBoxRatio a f x ∈ Ioo (0:ℝ) 1)
    (hg : ∀ l, l ≠ f → unitBoxRatio a l x < unitBoxRatio a f x) :
    ∃ j, x ∈ stableDeformationSet (unitBoxStage a) j := by
  obtain ⟨η,hη,he⟩ := smoothFaceProjection_eq_face_near a (fun w hw => by
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp hw; exact (unitBoxRatio_smooth a l).continuous) (unitBoxRatio_mem a f) h
    (fun w hw hn => by
      obtain ⟨l,_,rfl⟩ := List.mem_map.mp hw; exact hg l (fun e => hn (congrArg (unitBoxRatio a) e)))
  have ht : Tendsto boxScale atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨j,hj⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hη))
  refine ⟨j,mem_iInter.mpr fun n => mem_iInter.mpr fun hn => mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [he] with y hy
  exact (hy _ (boxScale_pos n) (hj n hn).le).trans (hy _ (boxScale_pos j) (hj j le_rfl).le).symm

/-- Avoiding the centre and the exit-ratio ties suffices at each interior point. -/
theorem unitBoxStage_stable_pt {d} {a x : E d} (ha : ∀ i, |a i| ≤ 1/2) (hx : x ≠ a)
    (ht : ∀ (i j : Fin d) (e e' : Bool), i ≠ j → x i ≠ unitBoxSide e →
      exitDifference i j (unitBoxSide e) (unitBoxSide e') x a ≠ 0) :
    ∃ N, x ∈ stableDeformationSet (unitBoxStage a) N := by
  by_cases he : ∃ f, 1 ≤ unitBoxRatio a f x
  · obtain ⟨f,hf⟩ := he; exact ⟨0,stable_at_exterior hf⟩
  have hn : ∃ i, x i ≠ a i := by
    by_contra! hall
    apply hx; ext i; exact hall i
  obtain ⟨i,hi⟩ := hn
  have pos : ∃ f, 0 < unitBoxRatio a f x := by
    have h := abs_le.mp (ha i)
    rcases lt_or_gt_of_ne hi with hl | hl
    · refine ⟨(i,false),div_pos_of_neg_of_neg (sub_neg.mpr hl) ?_⟩
      simp [unitBoxSide]; linarith
    · refine ⟨(i,true),div_pos (sub_pos.mpr hl) ?_⟩
      simp [unitBoxSide]; linarith
  obtain ⟨v,hv⟩ := pos
  obtain ⟨f,_,hm⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin d × Bool))
    (fun l => unitBoxRatio a l x) ⟨v,Finset.mem_univ _⟩
  have hp := hv.trans_le (hm v (Finset.mem_univ _))
  have Hden (i) (b : Bool) : unitBoxSide b-a i ≠ 0 := by
    have h := abs_le.mp (ha i); cases b <;> simp [unitBoxSide] <;> linarith
  refine stable_at_face ⟨hp,lt_of_not_ge (fun H => he ⟨f,H⟩)⟩ ?_
  intro l hn
  refine lt_of_le_of_ne (hm l (Finset.mem_univ _)) ?_
  intro eq
  by_cases hij : f.1 = l.1
  · obtain ⟨j,b⟩ := f
    obtain ⟨j',c⟩ := l
    change j=j' at hij; subst j'
    have hg := abs_le.mp (ha j)
    have hpos : 0 < unitBoxRatio a (j,c) x := eq ▸ hp
    cases b <;> cases c <;> first | exact hn rfl | simp [unitBoxRatio,unitBoxSide,div_pos_iff] at hp hpos; grind
  · have hx' : x f.1 ≠ unitBoxSide f.2 := by
      intro H
      apply he ⟨f,?_⟩
      simp [unitBoxRatio,H,div_self (Hden _ _)]
    apply ht f.1 l.1 f.2 l.2 hij hx'
    have h := (div_eq_div_iff (Hden l.1 l.2) (Hden f.1 f.2)).mp eq
    unfold exitDifference; linarith

/-- For almost every centre in the half-sized box, stabilization holds almost
everywhere for every member of any prescribed countable collection of measures. -/
theorem ae_unitBoxStage_stable {d} (hd : 0 < d) (μ : ℕ → Measure (E d)) [∀ i, SFinite (μ i)] :
    ∀ᵐ a ∂volume, (∀ i, |a i| ≤ 1/2) → ∀ j, ∀ᵐ x ∂μ j, ∃ N, x ∈ stableDeformationSet (unitBoxStage a) N := by
  let : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have hne (j) : ∀ᵐ a ∂volume, ∀ᵐ x ∂μ j, x ≠ a := by
    apply (Measure.ae_ae_comm (μ := volume) (ν := μ j) ?_).mpr
    · apply Eventually.of_forall
      intro x
      apply ae_iff.mpr
      simpa only [not_not,show {a : E d | x = a} = {x} by ext a; exact eq_comm] using (measure_singleton (μ := (volume : Measure (E d))) x)
    · exact (isClosed_eq continuous_snd continuous_fst).measurableSet.compl
  filter_upwards [ae_unique_radial_faces μ (fun _ => unitBoxSide),ae_all_iff.mpr hne] with a ht hne
  intro ha j
  filter_upwards [ht j,hne j] with x ht hx
  exact unitBoxStage_stable_pt ha hx ht

end FIFN.Euclidean
