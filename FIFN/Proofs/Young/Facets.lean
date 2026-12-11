module

public import FIFN.Proofs.Young.Columns

/-! # Directions incident to a base facet -/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

variable {d k : ℕ} {J K : Fin (k+1) ↪o Fin d} {i i' j j' : Fin (k+1)}

/-- Direction of either facet perpendicular to the i-th active axis. -/
def dropAxis (J : Fin (k+1) ↪o Fin d) (i : Fin (k+1)) : Fin k ↪o Fin d :=
  i.succAboveOrderEmb.trans J

theorem dropAxis_injective (J : Fin (k+1) ↪o Fin d) : Function.Injective (dropAxis J) := by
  intro i j h
  exact Fin.succAbove_left_injective (funext fun t => J.injective (DFunLike.congr_fun h t))

private theorem retained_axis (he : dropAxis K j = dropAxis J i) {a : Fin (k+1)}
    (ha : a ≠ j) : K a ∈ axes J := by
  obtain ⟨t,rfl⟩ := Fin.exists_succAbove_eq ha
  change dropAxis K j t ∈ axes J
  rw [he]
  exact mem_axes J (i.succAbove t)

/-- All the retained axes belong to J. If the omitted one also belonged
to J, the two ordered directions would coincide. -/
theorem transverse_of_drop (he : dropAxis K j = dropAxis J i) (hne : K ≠ J) :
    K j ∉ axes J := by
  intro hj
  have hc : (axes J).card = k+1 := by
    rw [axes, Finset.card_image_of_injective _ J.injective]
    simp
  have hK : K = (axes J).orderEmbOfFin hc := Finset.orderEmbOfFin_unique' hc fun a => by
    by_cases ha : a = j
    · exact ha.symm ▸ hj
    · exact retained_axis he ha
  exact hne (hK.trans (Finset.orderEmbOfFin_unique' hc (mem_axes J)).symm)

/-- A nonparallel cube can supply a transverse edge in only one direction. -/
theorem transverse_unique (he : dropAxis K j = dropAxis J i)
    (he' : dropAxis K j' = dropAxis J i') (hne : K ≠ J) : j = j' := by
  by_contra h
  exact transverse_of_drop he hne (retained_axis he' h)

/-- Index a base facet by the site on its positive side and the missing
axis. The opposite site is one step back along this axis. -/
def prevSite (y : Fin (k+1) → ℤ) (i : Fin (k+1)) : Fin (k+1) → ℤ :=
  fun a => y a - if a = i then 1 else 0

/-- A transverse cube over this facet has one extra, non-base direction.
Recording its index gives both endpoint heights without any choice. -/
def transverseFaces (J : Fin (k+1) ↪o Fin d) (i : Fin (k+1)) (y : Fin (k+1) → ℤ)
    (V : Chain d (k+1) (ZMod 2)) :=
  (V.support ×ˢ (Finset.univ : Finset (Fin (k+1)))).filter fun e =>
    e.1.dir ≠ J ∧ dropAxis e.1.dir e.2 = dropAxis J i ∧ site J e.1 = y

/-- Occupied boundary facets over the given base facet. -/
def defects (J : Fin (k+1) ↪o Fin d) (i : Fin (k+1)) (y : Fin (k+1) → ℤ)
    (V : Chain d (k+1) (ZMod 2)) :=
  (boundary V).support.filter fun F => F.dir = dropAxis J i ∧ site J F = y

/-- A common budget for all height tests and all threshold counts up to h. -/
def facetCost (J : Fin (k+1) ↪o Fin d) (i : Fin (k+1)) (y : Fin (k+1) → ℤ)
    (V : Chain d (k+1) (ZMod 2)) (h : ℕ) :=
  (transverseFaces J i y V).card + (defects J i y V).card * h

def endpoints (J : Fin (k+1) ↪o Fin d) (e : Cube d (k+1) × Fin (k+1)) :
    Height J × Height J :=
  (heightOf J (e.1.face e.2 false), heightOf J (e.1.face e.2 true))

theorem endpoints_near (J : Fin (k+1) ↪o Fin d) (e : Cube d (k+1) × Fin (k+1))
    (a : {a // a ∉ axes J}) :
    (endpoints J e).1 a - (endpoints J e).2 a ≤ 1 ∧
    (endpoints J e).2 a - (endpoints J e).1 a ≤ 1 := by
  simp only [endpoints, heightOf, Cube.face]
  split_ifs <;> omega

end FIFN.Young
