module

public import FIFN.Proofs.Cubical.DyadicPrism
public import FIFN.Proofs.Cubical.NestedSubdivision

/-! # Coordinate factorization of a simultaneous dyadic coarsening -/
@[expose] public section
noncomputable section
open scoped BigOperators Classical
namespace FIFN

@[simp] theorem partialPush_single {d p : ℕ} {G : Type*} [AddCommGroup G] (δ : Shift d) (A : Finset (Fin d)) (Q : Cube d p) (x : G) :
    partialPush δ A (Finsupp.single Q x) = partialCell δ A Q x := Finsupp.liftAddHom_apply_single _ _ _

theorem partialPush_empty {d p : ℕ} {G : Type*} [AddCommGroup G] (δ : Shift d) (R : Chain d p G) :
    partialPush δ ∅ R = R := by
  induction R using Finsupp.induction_linear with
  | zero => simp
  | add X Y hx hy => simp [hx,hy]
  | single Q x =>
    have ht : partialTile δ ∅ Q ∅ = Q := by apply Cube.ext <;> simp [partialTile,withBase]
    simp [partialCell,survivesAxes,ht]

theorem partialTile_insert {d p : ℕ} (δ : Shift d) (A : Finset (Fin d)) (Q : Cube d p)
    {a : Fin d} (ha : a ∉ A) (U : Finset (Fin d)) (hu : U ⊆ A) :
    slide (partialTile δ A Q U) a (offset (δ a) (Q.base a)) = partialTile δ (insert a A) Q U ∧
    slide (partialTile δ A Q U) a (offset (δ a) (Q.base a)+1) = partialTile δ (insert a A) Q (insert a U) := by
  have hU : a ∉ U := fun h => ha (hu h)
  constructor <;> apply Cube.ext
  all_goals first | rfl | funext c
  all_goals by_cases h : a=c
  all_goals first | subst c; simp [slide,partialTile,withBase,shiftVertex,ha,hU,add_assoc]
                  | simp [slide,partialTile,withBase,shiftVertex,h,Ne.symm h]

theorem partialPush_insert {d p : ℕ} {G : Type*} [AddCommGroup G] (δ : Shift d) {A : Finset (Fin d)}
    {a : Fin d} (ha : a ∉ A) (R : Chain d p G) :
    axisPush a (δ a) (partialPush δ A R) = partialPush δ (insert a A) R := by
  induction R using Finsupp.induction_linear with
  | zero => simp
  | add X Y hx hy => simp [hx,hy]
  | single Q x =>
    have hsurv : survivesAxes δ (insert a A) Q ↔ survivesAxes δ A Q ∧
        (a ∈ activeAxes Q → coarseIndex (Q.base a+1) (δ a) ≠ coarseIndex (Q.base a) (δ a)) := by
      simp [survivesAxes,and_comm]
    by_cases hs : survivesAxes δ A Q
    · simp only [partialPush_single,partialCell,ite_eq_left hs,AddMonoidHom.finsetSum_apply,Finsupp.singleAddHom_apply,map_sum]
      let U₀ := (A∩activeAxes Q).powerset
      have hbase U (hU : U ∈ U₀) : (partialTile δ A Q U).base a = Q.base a := by
        have h : a ∉ U := fun h => ha ((Finset.mem_inter.mp (Finset.mem_powerset.mp hU h)).1)
        simp [partialTile,withBase,ha,h]
      have htile U (hU : U ∈ U₀) := partialTile_insert δ A Q ha U ((Finset.mem_powerset.mp hU).trans Finset.inter_subset_left)
      by_cases hm : a ∈ activeAxes Q
      · have hset : insert a A ∩ activeAxes Q = insert a (A∩activeAxes Q) := by ext; simp; grind
        by_cases hc : coarseIndex (Q.base a+1) (δ a) = coarseIndex (Q.base a) (δ a)
        · rw [ite_eq_right (by simp [hsurv,hs,hm,hc])]
          apply Finset.sum_eq_zero
          intro U hU
          simp [axisPushCell,hbase U hU,show activeAxes (partialTile δ A Q U) = activeAxes Q from rfl,hm,hc]
        · rw [ite_eq_left (by simp [hsurv,hs,hm,hc]),AddMonoidHom.finsetSum_apply,hset,
            Finset.sum_powerset_insert (show a ∉ A∩activeAxes Q by simp [ha]),← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro U hU
          simp [axisPushCell,hbase U hU,show activeAxes (partialTile δ A Q U) = activeAxes Q from rfl,
            hm,hc,(htile U hU).1,(htile U hU).2]
      · have hset : insert a A ∩ activeAxes Q = A∩activeAxes Q := by ext; simp; grind
        rw [ite_eq_left (by simp [hsurv,hs,hm]),AddMonoidHom.finsetSum_apply,hset]
        apply Finset.sum_congr rfl
        intro U hU
        simp [axisPushCell,show activeAxes (partialTile δ A Q U) = activeAxes Q from rfl,hm,hbase U hU,(htile U hU).1]
    · simp [partialCell,hs,show ¬ survivesAxes δ (insert a A) Q from fun h => hs (hsurv.mp h).1]

private def tileBits {d p : ℕ} (Q : Cube d p) (t : Fin p → Fin 2) :=
  (Finset.univ.filter (fun i => t i = 1)).image Q.dir

private theorem mem_tileBits {d p : ℕ} (Q : Cube d p) (t : Fin p → Fin 2) (i : Fin p) :
    Q.dir i ∈ tileBits Q t ↔ t i = 1 := by simp [tileBits,Q.dir.injective.eq_iff]

theorem partialPush_univ {d p : ℕ} {G : Type*} [AddCommGroup G] (δ : Shift d) (R : Chain d p G) :
    partialPush δ Finset.univ R = subdivide 2 (coarsen δ R) := by
  induction R using Finsupp.induction_linear with
  | zero => simp
  | add X Y hx hy => simp [hx,hy]
  | single Q x =>
    have hs : survivesAxes δ Finset.univ Q ↔ survives δ Q := by
      constructor
      · intro h i; exact h _ (Finset.mem_univ _) (Finset.mem_image_of_mem _ (Finset.mem_univ i))
      · intro h a _ ha; obtain ⟨i,rfl⟩ := axis_index Q ha; exact h i
    by_cases h : survives δ Q
    · simp only [partialPush_single,partialCell,hs,ite_eq_left h,AddMonoidHom.finsetSum_apply,
        Finsupp.singleAddHom_apply,Finset.univ_inter,coarsen_single,subdivide_single]
      symm
      apply Finset.sum_bij (fun t _ => tileBits Q t)
      · intro t _; apply Finset.mem_powerset.mpr; exact Finset.image_subset_image (Finset.filter_subset _ _)
      · intro t _ s _ he
        funext i
        have hi := (mem_tileBits Q t i).symm.trans ((he ▸ Iff.rfl : Q.dir i ∈ tileBits Q t ↔ Q.dir i ∈ tileBits Q s).trans (mem_tileBits Q s i))
        have ht := (t i).isLt; have hs' := (s i).isLt
        apply Fin.ext
        rw [Fin.ext_iff,Fin.ext_iff] at hi; omega
      · intro U hU
        let t := fun i => if Q.dir i ∈ U then (1:Fin 2) else 0
        refine ⟨t,Finset.mem_univ _,?_⟩
        ext c
        by_cases hc : c ∈ activeAxes Q
        · obtain ⟨i,rfl⟩ := axis_index Q hc; simp [mem_tileBits,t]
        · have hn : c ∉ U := fun h => hc (Finset.mem_powerset.mp hU h)
          have ht : c ∉ tileBits Q t := fun h => hc (Finset.image_subset_image (Finset.filter_subset _ _) h)
          simp [hn,ht]
      · intro t _
        congr 1
        apply Cube.ext
        · funext c
          simp only [tile,coarseCube,partialTile,withBase,Finset.mem_univ,ite_true,offset_coarseIndex,Nat.cast_ofNat]
          congr 1
          by_cases hc : c ∈ activeAxes Q
          · obtain ⟨i,rfl⟩ := axis_index Q hc
            simp only [Q.dir.injective.eq_iff,Finset.sum_ite_eq',Finset.mem_univ,ite_true,mem_tileBits]
            have ht := (t i).isLt
            by_cases h' : t i = 1
            · simp [h']
            · have hn : t i = 0 := by apply Fin.ext; rw [Fin.ext_iff] at h'; omega
              simp [hn]
          · have h' i : Q.dir i ≠ c := fun he => hc (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he⟩)
            have hn : c ∉ tileBits Q t := fun h => hc (Finset.image_subset_image (Finset.filter_subset _ _) h)
            simp [h',hn]
        · rfl
    · simp [partialCell,hs,h]

end FIFN
