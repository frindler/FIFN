module

public import FIFN.Proofs.Young.CellParity

/-! # Comparing the children of two selected cells

Track the odd rectangles meeting each cell. If one child loses a rectangle
seen by the other, its parent contains a split. The margin at that split
then forces agreement of child labels on every common odd rectangle.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

variable {d p N : ℕ}

/-- On every active rectangle, both columns give the same child label. -/
def Aligned (J : Fin p ↪o Fin d) (σ : Fin N → Shift d) (j : ℕ)
    (X Y : Finset (Height J)) (P : Finset (HeightBox {a // a ∉ axes J})) (u : Height J) : Prop :=
  ∀ R ∈ traceBoxes J σ (j+1) X P (cell J σ (j+1) u),
    ∀ x ∈ R.part X, ∀ y ∈ R.part Y, cell J σ j x = cell J σ j y

variable {J : Fin p ↪o Fin d} {σ : Fin N → Shift d} {j b m M : ℕ}
  {X Y : Finset (Height J)} {P : Finset (HeightBox {a // a ∉ axes J})}
  {u v : Height J}

theorem Aligned.symm (h : Aligned J σ j X Y P u)
    (he : traceBoxes J σ (j+1) X P (cell J σ (j+1) u) =
      traceBoxes J σ (j+1) Y P (cell J σ (j+1) v)) :
    Aligned J σ j Y X P v :=
  fun R hr y hy x hx => (h R (he.symm ▸ hr) x hx y hy).symm

private theorem in_parent {t : Height J} {R : HeightBox {a // a ∉ axes J}}
    (ht : cell J σ (j+1) t = cell J σ (j+1) u)
    (hr : R ∈ traceBoxes J σ j X P (cell J σ j t)) :
    R ∈ traceBoxes J σ (j+1) X P (cell J σ (j+1) u) := by
  obtain ⟨ho,x,hx,he⟩ := mem_traceBoxes.mp hr
  exact mem_traceBoxes.mpr ⟨ho,x,hx,(cell_nested (Nat.le_succ j) he).trans ht⟩

/-- If a rectangle goes missing, its representative in the second parent
splits from v. Every other height in that parent splits from one of these
two, so its entire rectangle lies in the same child. -/
theorem aligned_of_missing (hp : ParityPartition X Y b m P)
    (he : traceBoxes J σ (j+1) X P (cell J σ (j+1) u) =
      traceBoxes J σ (j+1) Y P (cell J σ (j+1) v))
    (hY : Margins J σ M Y) (hm : 0 < M) (hj : j < N) (hs : m * M ≤ 2^j)
    (hv : v ∈ Y)
    (hmiss : ¬traceBoxes J σ j X P (cell J σ j u) ⊆ traceBoxes J σ j Y P (cell J σ j v)) :
    Aligned J σ j X Y P u := by
  obtain ⟨Q,hq,hn⟩ := Finset.not_subset.mp hmiss
  obtain ⟨ho,w,hw,hwv⟩ := mem_traceBoxes.mp (he ▸ in_parent rfl hq)
  have hne : cell J σ j w ≠ cell J σ j v :=
    fun e => hn (mem_traceBoxes.mpr ⟨ho,w,hw,e⟩)
  intro R hr x hx y hy
  obtain ⟨hor,z,hz,hzv⟩ := mem_traceBoxes.mp (he ▸ hr)
  have split : ∃ t ∈ Y, FirstSplit J σ j z t := by
    by_cases e : cell J σ j z = cell J σ j v
    · exact ⟨w,(HeightBox.mem_part.mp hw).1,fun f => hne (f.symm.trans e),hzv.trans hwv.symm⟩
    · exact ⟨v,hv,e,hzv⟩
  obtain ⟨t,ht,hzt⟩ := split
  have same : ∀ a, R.Contains a → cell J σ j a = cell J σ j z := by
    intro a ha
    have hd := hp.toGapPartition.entry_le (Finset.mem_filter.mp hor).1
      (HeightBox.mem_part.mp hz).2 ha
    exact hY.stable hm (HeightBox.mem_part.mp hz).1 ht hj hzt ((Nat.mul_le_mul_right M hd).trans hs)
  exact (same x (HeightBox.mem_part.mp hx).2).trans (same y (HeightBox.mem_part.mp hy).2).symm

private theorem Aligned.transfer (h : Aligned J σ j X Y P u)
    (he : traceBoxes J σ (j+1) X P (cell J σ (j+1) u) =
      traceBoxes J σ (j+1) Y P (cell J σ (j+1) v))
    {t : Height J} (ht : cell J σ (j+1) t = cell J σ (j+1) u)
    {R : HeightBox {a // a ∉ axes J}} (hr : R ∈ traceBoxes J σ j X P (cell J σ j t)) :
    R ∈ traceBoxes J σ j Y P (cell J σ j t) ∧
      ∃ z ∈ Y, cell J σ (j+1) z = cell J σ (j+1) v ∧ cell J σ j z = cell J σ j t := by
  have hr' := in_parent ht hr
  obtain ⟨ho,y,hy,hp⟩ := mem_traceBoxes.mp (he ▸ hr')
  obtain ⟨_,x,hx,hc⟩ := mem_traceBoxes.mp hr
  have e := (h R hr' x hx y hy).symm.trans hc
  exact ⟨mem_traceBoxes.mpr ⟨ho,y,hy,e⟩,y,(HeightBox.mem_part.mp hy).1,hp,e⟩

/-- An occupied trace transfers with its entire set of rectangles. One
transferred witness places the child inside the second parent, allowing
the reverse inclusion. -/
theorem Aligned.transport (h : Aligned J σ j X Y P u)
    (he : traceBoxes J σ (j+1) X P (cell J σ (j+1) u) =
      traceBoxes J σ (j+1) Y P (cell J σ (j+1) v))
    (hne : (traceBoxes J σ j X P (cell J σ j u)).Nonempty) :
    traceBoxes J σ j X P (cell J σ j u) = traceBoxes J σ j Y P (cell J σ j u) ∧
      ∃ z ∈ Y, cell J σ (j+1) z = cell J σ (j+1) v ∧ cell J σ j z = cell J σ j u := by
  obtain ⟨R,hr⟩ := hne
  obtain ⟨z,hz,hp,hc⟩ := (h.transfer he rfl hr).2
  refine ⟨Finset.Subset.antisymm (fun _ ht => (h.transfer he rfl ht).1) ?_,z,hz,hp,hc⟩
  rw [← hc]
  exact fun _ ht => ((h.symm he).transfer he.symm hp ht).1

end FIFN.Young
