module

public import FIFN.Definitions.Currents

/-! # Mass, support, and integer multiplicities for Euclidean currents -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical ENNReal NNReal
open MeasureTheory Set
namespace FIFN.Euclidean

@[simp] theorem bdry_add {d k : ℕ} (R S : Functional d (k+1)) : bdry (R+S) = bdry R + bdry S := rfl
@[simp] theorem bdry_sub {d k : ℕ} (R S : Functional d (k+1)) : bdry (R-S) = bdry R - bdry S := rfl
@[simp] theorem bdry_neg {d k : ℕ} (R : Functional d (k+1)) : bdry (-R) = -bdry R := rfl
@[simp] theorem bdry_zero {d k : ℕ} : bdry (0 : Functional d (k+1)) = 0 := rfl
@[simp] theorem mass_zero {d k : ℕ} : mass (0 : Functional d k) = 0 := by simp [mass]
@[simp] theorem mass_neg {d k : ℕ} (T : Functional d k) : mass (-T) = mass T := by simp [mass]

theorem eval_le_mass {d k : ℕ} (R : Functional d k) (ω : Test d k) (h : ∀ x, ‖ω.val x‖ ≤ 1) :
    ENNReal.ofReal |R ω| ≤ mass R := le_iSup_of_le ω (le_iSup_of_le h le_rfl)

theorem mass_add {d k : ℕ} (R S : Functional d k) : mass (R+S) ≤ mass R + mass S := by
  apply iSup_le fun ω => iSup_le fun h => ?_
  calc
    ENNReal.ofReal |R ω + S ω| ≤ ENNReal.ofReal (|R ω| + |S ω|) := ENNReal.ofReal_le_ofReal (abs_add_le _ _)
    _ = _ + _ := ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
    _ ≤ _ := add_le_add (eval_le_mass R ω h) (eval_le_mass S ω h)

theorem notMem_support_iff {d k : ℕ} (T : Functional d k) (x : E d) :
    x ∉ support T ↔ ∃ U : Set (E d), IsOpen U ∧ x ∈ U ∧ ∀ ω : Test d k, tsupport ω.val ⊆ U → T ω = 0 := by
  change (¬ ∀ U : Set (E d), IsOpen U → x ∈ U → ∃ ω : Test d k, tsupport ω.val ⊆ U ∧ T ω ≠ 0) ↔ _
  push Not
  rfl

theorem isClosed_support {d k : ℕ} (T : Functional d k) : IsClosed (support T) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro x hx
  obtain ⟨U,ho,hxU,hU⟩ := (notMem_support_iff T x).mp hx
  exact ⟨U,fun y hy => (notMem_support_iff T y).mpr ⟨U,ho,hy,hU⟩,ho,hxU⟩

theorem support_add_subset {d k : ℕ} (R S : Functional d k) : support (R+S) ⊆ support R ∪ support S := by
  intro x hx
  by_contra h
  obtain ⟨U,hU,hu,hr⟩ := (notMem_support_iff R x).mp (fun h' => h (Or.inl h'))
  obtain ⟨V,hV,hv,hs⟩ := (notMem_support_iff S x).mp (fun h' => h (Or.inr h'))
  apply ((notMem_support_iff _ x).mpr ⟨U∩V,hU.inter hV,⟨hu,hv⟩,?_⟩) hx
  intro ω hw
  simp [hr ω (hw.trans inter_subset_left),hs ω (hw.trans inter_subset_right)]

@[simp] theorem support_neg {d k : ℕ} (R : Functional d k) : support (-R) = support R := by
  ext x; simp [support]

theorem normal_of_integral {d k : ℕ} {T : Functional d k} (h : integral T) : normal T := by cases k <;> exact h.1

theorem mass_finite {d k : ℕ} {T : Functional d k} (h : normal T) : mass T ≠ ⊤ := by
  cases k with | zero => exact h.2 | succ k => exact h.2.1

theorem support_compact {d k : ℕ} {T : Functional d k} (h : normal T) : IsCompact (support T) := by
  cases k <;> exact h.1

theorem support_bdry_subset {d k : ℕ} (T : Functional d (k+1)) : support (bdry T) ⊆ support T := by
  intro x hx
  by_contra h
  obtain ⟨U,ho,hu,hU⟩ := (notMem_support_iff T x).mp h
  apply ((notMem_support_iff _ x).mpr ⟨U,ho,hu,?_⟩) hx
  intro ω hw
  apply hU (exterior ω)
  let L := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := k) ℝ (E d) ℝ
  exact (tsupport_comp_subset (g := L) (map_zero L) _).trans ((tsupport_fderiv_subset ℝ).trans hw)

theorem normal_bdry {d k : ℕ} {T : Functional d (k+1)} (h : normal T) : normal (bdry T) := by
  have hc := h.1.of_isClosed_subset (isClosed_support _) (support_bdry_subset T)
  cases k with
  | zero => exact ⟨hc,h.2.2⟩
  | succ k => exact ⟨hc,h.2.2,by simp⟩

theorem support_zero {d k} : support (0 : Functional d k) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x
  exact (notMem_support_iff _ x).mpr ⟨univ,isOpen_univ,mem_univ _,fun _ _ => rfl⟩

theorem integerRectifiable_zero {d k : ℕ} : integerRectifiable (0 : Functional d k) := by
  refine ⟨0, 0, fun _ => ⟨0, LipschitzWith.const _⟩, ?_, ?_, ?_, ?_⟩ <;> simp

theorem normal_zero {d k : ℕ} : normal (0 : Functional d k) := by
  cases k <;> simp [normal, support_zero]

theorem integral_zero {d k : ℕ} : integral (0 : Functional d k) := by
  cases k <;> simp [integral, normal_zero, integerRectifiable_zero]

theorem integral_bdry {d k : ℕ} {T : Functional d (k+1)} (h : integral T) : integral (bdry T) := by
  have hn := normal_bdry h.1
  cases k with
  | zero => exact ⟨hn,h.2.2⟩
  | succ k => exact ⟨hn,h.2.2,by simpa using integerRectifiable_zero (d := d) (k := k)⟩

theorem normal_add {d k : ℕ} {R S : Functional d k} (hr : normal R) (hs : normal S) : normal (R+S) := by
  have hc := ((support_compact hr).union (support_compact hs)).of_isClosed_subset (isClosed_support _) (support_add_subset R S)
  have hm := (mass_add R S).trans_lt (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr (mass_finite hr),lt_top_iff_ne_top.mpr (mass_finite hs)⟩)
  cases k with
  | zero => exact ⟨hc,hm.ne⟩
  | succ k => exact ⟨hc,hm.ne,((mass_add _ _).trans_lt (ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr hr.2.2,lt_top_iff_ne_top.mpr hs.2.2⟩)).ne⟩

theorem normal_neg {d k : ℕ} {R : Functional d k} (hr : normal R) : normal (-R) := by
  cases k <;> simpa [normal] using hr

theorem integerRectifiable_neg {d k : ℕ} {T : Functional d k} (h : integerRectifiable T) : integerRectifiable (-T) := by
  obtain ⟨f,θ,hf,hi,ha,hs,ht⟩ := h
  refine ⟨f,fun n x => -θ n x,hf,fun n => ?_,?_,?_,fun ω => ?_⟩
  · simpa using (hi n).neg
  · simpa using ha
  · simpa using hs
  · simpa only [Int.cast_neg,neg_mul,integral_neg,LinearMap.neg_apply] using (ht ω).neg

theorem integerRectifiable_add {d k : ℕ} {T S : Functional d k} (hT : integerRectifiable T) (hS : integerRectifiable S) :
    integerRectifiable (T+S) := by
  obtain ⟨f,θ,hf,hθ,ha,hs,ht⟩ := hT
  obtain ⟨g,φ,hg,hφ,hb,hs',ht'⟩ := hS
  let mix {α : Type} (a b : ℕ → α) (n : ℕ) := if n%2 = 0 then a (n/2) else b (n/2)
  have even {α : Type} (a b : ℕ → α) (n : ℕ) : mix a b (2*n) = a n := by simp [mix]
  have odd {α : Type} (a b : ℕ → α) (n : ℕ) : mix a b (2*n+1) = b n := by simp [mix,Nat.add_div]
  refine ⟨mix f g,mix θ φ,?_,?_,?_,?_,?_⟩
  · intro n; by_cases h : n%2=0 <;> simp [mix,h,hf,hg]
  · intro n; by_cases h : n%2=0 <;> simp [mix,h,hθ,hφ]
  · intro n; by_cases h : n%2=0 <;> simp [mix,h,ha,hb]
  · apply HasSum.summable
    apply HasSum.even_add_odd
    · simpa only [even] using hs.hasSum
    · simpa only [odd] using hs'.hasSum
  · intro ω
    apply HasSum.even_add_odd
    · simpa only [even] using ht ω
    · simpa only [odd] using ht' ω

theorem integral_add {d k : ℕ} {R S : Functional d k} (hr : integral R) (hs : integral S) : integral (R+S) := by
  have hn := normal_add (normal_of_integral hr) (normal_of_integral hs)
  cases k with
  | zero => exact ⟨hn,integerRectifiable_add hr.2 hs.2⟩
  | succ k => exact ⟨hn,integerRectifiable_add hr.2.1 hs.2.1,integerRectifiable_add hr.2.2 hs.2.2⟩

theorem integral_neg {d k : ℕ} {R : Functional d k} (hr : integral R) : integral (-R) := by
  have hn := normal_neg (normal_of_integral hr)
  cases k with
  | zero => exact ⟨hn,integerRectifiable_neg hr.2⟩
  | succ k => exact ⟨hn,integerRectifiable_neg hr.2.1,integerRectifiable_neg hr.2.2⟩

theorem integral_sub {d k : ℕ} {R S : Functional d k} (hr : integral R) (hs : integral S) : integral (R-S) := by
  simpa [sub_eq_add_neg] using integral_add hr (integral_neg hs)

end FIFN.Euclidean
