module

public import FIFN.Proofs.Young.GoodSites

/-! # Separated lattice rectangles

Only the occupied heights need to be partitioned. Each rectangle meets
the set, and distinct rectangles are separated along at least one axis.
-/

@[expose] public section
noncomputable section
open scoped Classical
namespace FIFN.Young

/-- Closed integer coordinate intervals, allowing singleton sides. -/
structure HeightBox (ι : Type) where
  lo : ι → ℤ
  hi : ι → ℤ

variable {ι : Type} {X Y : Finset (ι → ℤ)} {P : Finset (HeightBox ι)}
  {b m : ℕ} {R Q : HeightBox ι} {z : ι → ℤ}

def HeightBox.Contains (R : HeightBox ι) (z : ι → ℤ) : Prop :=
  ∀ a, R.lo a ≤ z a ∧ z a ≤ R.hi a

def HeightBox.part (R : HeightBox ι) (X : Finset (ι → ℤ)) := X.filter R.Contains

theorem HeightBox.mem_part : z ∈ R.part X ↔ z ∈ X ∧ R.Contains z := Finset.mem_filter

/-- A strict gap keeps either rectangle clear of the other for b enlargements. -/
def HeightBox.Separated (R Q : HeightBox ι) (b : ℕ) : Prop :=
  ∃ a, R.hi a + b < Q.lo a ∨ Q.hi a + b < R.lo a

theorem HeightBox.Separated.symm (h : R.Separated Q b) : Q.Separated R b := by
  obtain ⟨a,ha⟩ := h
  exact ⟨a,ha.symm⟩

/-- Every endpoint comes from an occupied height in this rectangle. -/
def HeightBox.Tight (R : HeightBox ι) (X : Finset (ι → ℤ)) : Prop :=
  ∀ a, (∃ z ∈ R.part X, z a = R.lo a) ∧ (∃ z ∈ R.part X, z a = R.hi a)

/-- A partition of X by occupied rectangles with a common gap and width bound. -/
structure GapPartition (X : Finset (ι → ℤ)) (b m : ℕ) (P : Finset (HeightBox ι)) : Prop where
  cover : ∀ z ∈ X, ∃ R ∈ P, R.Contains z
  hits : ∀ R ∈ P, (R.part X).Nonempty
  tight : ∀ R ∈ P, R.Tight X
  small : ∀ R ∈ P, ∀ a, R.hi a - R.lo a ≤ m
  separated : ∀ R ∈ P, ∀ Q ∈ P, R ≠ Q → R.Separated Q b

theorem HeightBox.Separated.excludes (h : R.Separated Q b) (hq : Q.Contains z) :
    ¬ R.Contains z := by
  obtain ⟨a,ha⟩ := h
  intro hr
  have := hq a
  have := hr a
  omega

theorem GapPartition.unique (hp : GapPartition X b m P) (hr : R ∈ P) (hq : Q ∈ P)
    (hz : R.Contains z) (hz' : Q.Contains z) : R = Q := by
  by_contra h
  exact (hp.separated R hr Q hq h).excludes hz' hz

theorem GapPartition.diameter (hp : GapPartition X b m P) (hr : R ∈ P)
    {x y : ι → ℤ} (hx : R.Contains x) (hy : R.Contains y) (a : ι) :
    |x a - y a| ≤ (m : ℤ) := by
  have := hp.small R hr a
  have := hx a
  have := hy a
  rw [abs_le]
  omega

/-- No occupied height can enter a rectangle during its first b enlargements. -/
theorem GapPartition.isolated [Fintype ι] (hp : GapPartition X b m P) (hr : R ∈ P)
    (hz : z ∈ X) : rectEntry R.lo R.hi z = 0 ∨ b < rectEntry R.lo R.hi z := by
  obtain ⟨Q,hq,hz'⟩ := hp.cover z hz
  by_cases he : R = Q
  · subst Q
    left
    exact Nat.eq_zero_of_le_zero ((rectEntry_le_iff ..).mpr (by simpa [HeightBox.Contains] using hz'))
  · right
    obtain ⟨a,ha⟩ := hp.separated R hr Q hq he
    have := hz' a
    have := (rectEntry_le_iff R.lo R.hi z _).mp le_rfl a
    omega

/-- If no gap starts at the current height, advance by at most b and
discard that height. There are at most `S.card - 1` such steps. -/
private theorem exists_gap (S : Finset (ι → ℤ)) (b : ℕ) (a : ι)
    {x y : ι → ℤ} (hx : x ∈ S) (hy : y ∈ S)
    (h : ((S.card - 1 : ℕ) : ℤ) * b < y a - x a) :
    ∃ t : ℤ, x a ≤ t ∧ t + b < y a ∧ ∀ z ∈ S, z a ≤ t ∨ t + b < z a := by
  induction S using Finset.strongInductionOn generalizing x with
  | _ S ih =>
    have hxy : x a < y a := by
      have hn : 0 ≤ ((S.card - 1 : ℕ) : ℤ) * b := by positivity
      omega
    have hy' : y ∈ S.erase x := Finset.mem_erase.mpr ⟨fun e => by subst y; omega, hy⟩
    have hc := Finset.card_pos.mpr ⟨y,hy'⟩
    have he : ((S.card - 1 : ℕ) : ℤ) * b =
        (((S.erase x).card - 1 : ℕ) : ℤ) * b + b := by
      rw [← add_one_mul]
      congr 1
      rw [Finset.card_erase_of_mem hx] at hc ⊢
      omega
    rw [he] at h
    by_cases hg : ∀ z ∈ S, z a ≤ x a ∨ x a + b < z a
    · have := hg y hy
      exact ⟨x a,le_rfl,by omega,hg⟩
    push Not at hg
    obtain ⟨z,hz,hxz,hzb⟩ := hg
    have hz' : z ∈ S.erase x := Finset.mem_erase.mpr ⟨fun e => by subst z; omega,hz⟩
    obtain ⟨t,ht,ht',hg⟩ := ih _ (Finset.erase_ssubset hx) hz' hy' (by omega)
    refine ⟨t,by omega,ht',fun w hw => ?_⟩
    by_cases e : w = x
    · subst w
      exact Or.inl (by omega)
    · exact hg w (Finset.mem_erase.mpr ⟨e,hw⟩)

private theorem HeightBox.part_mono (R : HeightBox ι) (h : X ⊆ Y) : R.part X ⊆ R.part Y :=
  Finset.filter_subset_filter _ h

private theorem HeightBox.Tight.mono (ht : R.Tight X) (h : X ⊆ Y) : R.Tight Y := by
  intro a
  obtain ⟨⟨x,hx,ex⟩,y,hy,ey⟩ := ht a
  exact ⟨⟨x,R.part_mono h hx,ex⟩,y,R.part_mono h hy,ey⟩

/-- Reassemble two partitions across a cut. Tightness keeps each
rectangle on its own side, even when some coordinates repeat. -/
private theorem GapPartition.join {A B : Finset (ι → ℤ)} {U W : Finset (HeightBox ι)}
    (hu : GapPartition A b m U) (hw : GapPartition B b m W) (ha : A ⊆ X) (hb : B ⊆ X)
    (hc : ∀ z ∈ X, z ∈ A ∨ z ∈ B) (a : ι) (t : ℤ)
    (hl : ∀ z ∈ A, z a ≤ t) (hr : ∀ z ∈ B, t + b < z a) :
    GapPartition X b m (U ∪ W) := by
  have cross (R) (hR : R ∈ U) (Q) (hQ : Q ∈ W) : R.Separated Q b := by
    obtain ⟨x,hx,ex⟩ := (hu.tight R hR a).2
    obtain ⟨y,hy,ey⟩ := (hw.tight Q hQ a).1
    have := hl x (HeightBox.mem_part.mp hx).1
    have := hr y (HeightBox.mem_part.mp hy).1
    exact ⟨a, Or.inl (by omega)⟩
  constructor
  · intro z hz
    rcases hc z hz with h | h
    · obtain ⟨R,hR,he⟩ := hu.cover z h
      exact ⟨R,Finset.mem_union_left _ hR,he⟩
    · obtain ⟨R,hR,he⟩ := hw.cover z h
      exact ⟨R,Finset.mem_union_right _ hR,he⟩
  · intro R hR
    rcases Finset.mem_union.mp hR with h | h
    · exact (hu.hits R h).mono (R.part_mono ha)
    · exact (hw.hits R h).mono (R.part_mono hb)
  · intro R hR
    exact (Finset.mem_union.mp hR).elim (fun h => (hu.tight R h).mono ha)
      (fun h => (hw.tight R h).mono hb)
  · intro R hR
    exact (Finset.mem_union.mp hR).elim (hu.small R) (hw.small R)
  · intro R hR Q hQ hne
    rcases Finset.mem_union.mp hR with hR | hR <;> rcases Finset.mem_union.mp hQ with hQ | hQ
    · exact hu.separated R hR Q hQ hne
    · exact cross R hR Q hQ
    · exact (cross Q hQ R hR).symm
    · exact hw.separated R hR Q hQ hne

/-- Split only when some coordinate is too wide. A gap then gives two
strictly smaller problems. Otherwise the bounding rectangle suffices. -/
theorem exists_gap_partition (X : Finset (ι → ℤ)) (b m : ℕ) (hm : (X.card - 1) * b ≤ m) :
    ∃ P, GapPartition X b m P := by
  induction X using Finset.strongInductionOn with
  | _ X ih =>
    rcases X.eq_empty_or_nonempty with rfl | hn
    · exact ⟨∅, by constructor <;> simp⟩
    by_cases narrow : ∀ a, ∀ x ∈ X, ∀ y ∈ X, y a - x a ≤ (m:ℤ)
    · choose l hl hmin using fun a => X.exists_min_image (fun z => z a) hn
      choose u hu hmax using fun a => X.exists_max_image (fun z => z a) hn
      let R : HeightBox ι := ⟨fun a => l a a, fun a => u a a⟩
      have inside (z) (hz : z ∈ X) : R.Contains z := fun a => ⟨hmin a z hz,hmax a z hz⟩
      have mem (z) (hz : z ∈ X) : z ∈ R.part X := HeightBox.mem_part.mpr ⟨hz,inside z hz⟩
      refine ⟨{R},fun z hz => ⟨R,Finset.mem_singleton_self _,inside z hz⟩,?_,?_,?_,?_⟩
      · simp only [Finset.mem_singleton, forall_eq]
        exact ⟨hn.choose,mem _ hn.choose_spec⟩
      · simp only [Finset.mem_singleton, forall_eq]
        exact fun a => ⟨⟨l a,mem _ (hl a),rfl⟩,u a,mem _ (hu a),rfl⟩
      · simp only [Finset.mem_singleton, forall_eq]
        exact fun a => narrow a (l a) (hl a) (u a) (hu a)
      · simp
    push Not at narrow
    obtain ⟨a,x,hx,y,hy,hxy⟩ := narrow
    obtain ⟨t,hl,hr,hgap⟩ := exists_gap X b a hx hy
      (lt_of_le_of_lt (by exact_mod_cast hm) hxy)
    let A := X.filter fun z => z a ≤ t
    let B := X.filter fun z => t + b < z a
    have ha : A ⊂ X := (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
      ⟨y,hy,fun e => by have := (Finset.mem_filter.mp e).2; omega⟩
    have hb : B ⊂ X := (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
      ⟨x,hx,fun e => by have := (Finset.mem_filter.mp e).2; omega⟩
    have bound (Z) (hz : Z ⊆ X) : (Z.card - 1) * b ≤ m :=
      (Nat.mul_le_mul_right b (Nat.sub_le_sub_right (Finset.card_le_card hz) 1)).trans hm
    obtain ⟨U,hu⟩ := ih A ha (bound A ha.1)
    obtain ⟨W,hw⟩ := ih B hb (bound B hb.1)
    refine ⟨_,hu.join hw ha.1 hb.1 ?_ a t (fun _ e => (Finset.mem_filter.mp e).2)
      (fun _ e => (Finset.mem_filter.mp e).2)⟩
    intro z hz
    simpa [A,B,hz] using hgap z hz

end FIFN.Young
