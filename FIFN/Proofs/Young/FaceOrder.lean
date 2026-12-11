module

public import FIFN.Proofs.Young.Anchors

/-! # Occupied faces in coarse-to-fine order

Keep the level with each face, since the same cube index can occur at
different meshes. Break ties at one mesh by lower corner and direction.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

abbrev LevelFace (d p : ℕ) := ℕ × Cube d p

variable {d p k : ℕ}

def faceMesh (i : LevelFace d p) : ℕ := 2^i.1

def faceAnchor (b : Fin d → ℤ) (D : Chain d p (ZMod 2)) (i : LevelFace d p) :=
  anchor b D i.1 i.2

def levelFaces (b : Fin d → ℤ) (D : Chain d p (ZMod 2)) (R : ℕ) : Finset (LevelFace d p) :=
  (Finset.range (Nat.log 2 R + 1)).biUnion fun n =>
    (dyadicLevel b D n).support.image (Prod.mk n)

/-- No extra bound on the level is needed for a chain in the box. -/
theorem fits.mem_levelFaces {b : Fin d → ℤ} {R : ℕ} {D : Chain d (k+1) (ZMod 2)}
    (hd : fits b R D) {i : LevelFace d (k+1)} :
    i ∈ levelFaces b D R ↔ i.2 ∈ (dyadicLevel b D i.1).support := by
  rw [levelFaces, Finset.mem_biUnion]
  constructor
  · rintro ⟨n,_,hi⟩
    obtain ⟨Q,hq,rfl⟩ := Finset.mem_image.mp hi
    exact hq
  · intro hi
    have hn := Nat.le_log_of_pow_le (by decide : 1 < 2) (hd.mesh_le hi)
    exact ⟨i.1,Finset.mem_range.mpr (Nat.lt_succ_of_le hn),Finset.mem_image.mpr ⟨i.2,hi,rfl⟩⟩

def faceKey (i : LevelFace d p) : ℕᵒᵈ ×ₗ (Lex (Fin d → ℤ) ×ₗ Lex (Fin p → Fin d)) :=
  toLex (OrderDual.toDual i.1, toLex (toLex i.2.base, toLex (fun a => i.2.dir a)))

theorem faceKey_injective : Function.Injective (faceKey (d := d) (p := p)) := by
  intro i j h
  have e := toLex.injective h
  have q := toLex.injective (congrArg Prod.snd e)
  have n := congrArg Prod.fst e
  exact Prod.ext n (Cube.ext
    (toLex.injective (congrArg Prod.fst q))
    (DFunLike.ext _ _ (congrFun (toLex.injective (congrArg Prod.snd q)))))

theorem faceKey_mesh {i j : LevelFace d p} (h : faceKey i ≤ faceKey j) :
    faceMesh j ≤ faceMesh i :=
  Nat.pow_le_pow_right (by decide) (Prod.Lex.monotone_fst (faceKey i) (faceKey j) h)

end FIFN.Young
