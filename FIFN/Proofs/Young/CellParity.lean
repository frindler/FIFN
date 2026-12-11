module

public import FIFN.Proofs.Young.OddChild

/-! # Odd rectangles in a grid cell

At scales where the margin covers the rectangle width, all heights of
one column in a given rectangle belong to the same cell. We can therefore
count parity in the cell by counting just the odd rectangles meeting it.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

variable {d p N j b m M : ℕ} {J : Fin p ↪o Fin d} {σ : Fin N → Shift d}
  {X Z : Finset (Height J)} {P : Finset (HeightBox {a // a ∉ axes J})}
  {R : HeightBox {a // a ∉ axes J}} {u v c : Height J}

/-- Odd rectangles with a height of the column in the specified cell. -/
def traceBoxes (J : Fin p ↪o Fin d) (σ : Fin N → Shift d) (j : ℕ)
    (X : Finset (Height J)) (P : Finset (HeightBox {a // a ∉ axes J})) (c : Height J) :=
  (oddBoxes P X).filter fun R => ∃ z ∈ R.part X, cell J σ j z = c

theorem mem_traceBoxes : R ∈ traceBoxes J σ j X P c ↔
    R ∈ oddBoxes P X ∧ ∃ z ∈ R.part X, cell J σ j z = c :=
  Finset.mem_filter

theorem traceBoxes_top (J : Fin p ↪o Fin d) (σ : Fin N → Shift d)
    (X : Finset (Height J)) (P : Finset (HeightBox {a // a ∉ axes J})) (u : Height J)
    (ht : ∀ x ∈ X, cell J σ N x = cell J σ N u) :
    traceBoxes J σ N X P (cell J σ N u) = oddBoxes P X := by
  apply Finset.filter_true_of_mem
  intro R hr
  have ho : Odd (R.part X).card := (Finset.mem_filter.mp hr).2
  obtain ⟨z,hz⟩ := Finset.card_pos.mp ho.pos
  exact ⟨z,hz,ht z (HeightBox.mem_part.mp hz).1⟩

theorem GapPartition.part_cell (hp : GapPartition Z b m P) (hm : 0 < M)
    (hxM : Margins J σ M X)
    (ht : ∀ x ∈ X, ∀ y ∈ X, cell J σ N x = cell J σ N y)
    (hsize : m * M ≤ 2^j) (hr : R ∈ P) (hu : u ∈ R.part X) (hv : v ∈ R.part X) :
    cell J σ j u = cell J σ j v := by
  obtain ⟨hu,hru⟩ := HeightBox.mem_part.mp hu
  obtain ⟨hv,hrv⟩ := HeightBox.mem_part.mp hv
  exact hxM.same_cell hm hu hv (ht u hu v hv)
    ((Nat.mul_le_mul_right M (hp.entry_le hr hru hrv)).trans hsize)

theorem GapPartition.cell_odd (hp : GapPartition Z b m P) (hx : X ⊆ Z)
    (hm : 0 < M) (hxM : Margins J σ M X)
    (ht : ∀ x ∈ X, ∀ y ∈ X, cell J σ N x = cell J σ N y)
    (hsize : m * M ≤ 2^j) :
    Odd (cellPart J σ j X c).card ↔ Odd (traceBoxes J σ j X P c).card := by
  let Q := P.filter fun R => ∃ z ∈ R.part X, cell J σ j z = c
  have ho : traceBoxes J σ j X P c = oddBoxes Q X := by
    simp only [traceBoxes, oddBoxes, Q, Finset.filter_filter, and_comm]
  have hu : Q.biUnion (fun R => R.part X) = cellPart J σ j X c := by
    ext z
    rw [Finset.mem_biUnion, cellPart, Finset.mem_filter]
    constructor
    · rintro ⟨R,hr,hz⟩
      obtain ⟨hr,y,hy,he⟩ := Finset.mem_filter.mp hr
      exact ⟨(HeightBox.mem_part.mp hz).1, (hp.part_cell hm hxM ht hsize hr hz hy).trans he⟩
    · rintro ⟨hz,he⟩
      obtain ⟨R,hr,hrz⟩ := hp.cover z (hx hz)
      have hmz := HeightBox.mem_part.mpr ⟨hz,hrz⟩
      exact ⟨R,Finset.mem_filter.mpr ⟨hr,z,hmz,he⟩,hmz⟩
  rw [ho, hp.odd_subfamily_iff (show Q ⊆ P from Finset.filter_subset _ _) X, hu]

end FIFN.Young
