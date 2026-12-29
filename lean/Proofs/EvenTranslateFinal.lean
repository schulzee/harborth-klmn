import EvenScalarFinite
import EvenTranslateStage
import EvenGapBridge
import EvenStageCaps

/-! Extend the final finite coefficient array by zero. Its support lies
in the scalar strips. -/
namespace Harborth.EvenStage.OrderOne.Shift
open Harborth.EvenScalar.Grid
noncomputable section
variable {K : Type} [Field K] {a d : ℕ}
  (D : Data K (2*a) (2*d)) (b : Fin (2*a)) (c : Fin (2*d))

private abbrev Cell (K : Type) (a d : ℕ) := Array4 K (d+1) (a+1)

private def extendCell : Cell K a d →ₗ[K] EvenScalar.Coeff K where
  toFun A i k j l := if h : i < d+2 ∧ k < a+2 ∧ j < d+2 ∧ l < a+2 then
    A ⟨i,h.1⟩ ⟨j,h.2.2.1⟩ ⟨k,h.2.1⟩ ⟨l,h.2.2.2⟩ else 0
  map_add' := by intro A B; funext i k j l; simp only [Pi.add_apply]; split <;> simp
  map_smul' := by intro x A; funext i k j l; simp only [RingHom.id_apply,Pi.smul_apply]; split <;> simp

private lemma inj_extend : Function.Injective (extendCell (K:=K) (a:=a) (d:=d)) := by
  intro A B eq
  funext i j k l
  simpa [extendCell,i.isLt,j.isLt,k.isLt,l.isLt] using congrFun
    (congrFun (congrFun (congrFun eq i.val) k.val) j.val) l.val

private lemma poly_extend (A : Cell K a d) :
    poly a d (extendCell A) = fun u x v y => val A u v x y := by
  funext u x v y
  simp only [poly,EvenScalar.part,EvenScalar.Index,EvenScalar.term,Fintype.sum_prod_type,
    Finset.mul_sum,val,extendCell,LinearMap.coe_mk,AddHom.coe_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun l _ => ?_
  rw [dif_pos ⟨i.isLt,k.isLt,j.isLt,l.isLt⟩]
  ring

private lemma finalFits [CharP K 2] (A : Cell K a d)
    (h : Fits D b c (fun i j k l => ColumnHit K d a 2 k i l j) A) :
    Solution D b c (extendCell A) := by
  obtain ⟨cap,alt,cross,keys⟩ := h
  refine ⟨?_,⟨?_,?_⟩,?_,?_⟩
  · intro i k j l nz
    simp only [extendCell,LinearMap.coe_mk,AddHom.coe_mk] at nz
    split at nz
    · rename_i bnd
      apply (EvenScalar.translated_iff _ _ _ _).mpr
      exact translated_caps_reverse (cap _ _ _ _ nz)
        (cap _ _ _ _ (by rw [← alt.1]; exact nz))
    exact (nz rfl).elim
  · intro i k j l
    simp only [extendCell,LinearMap.coe_mk,AddHom.coe_mk]
    split <;> split
    · exact alt.1 _ _ _ _
    · omega
    · omega
    rfl
  · intro i k
    simp only [extendCell,LinearMap.coe_mk,AddHom.coe_mk]
    split
    · exact alt.2 _ _
    rfl
  · rwa [poly_extend]
  rw [poly_extend]
  intro w hw r hr t ht k hk l hl
  have e := keys w hw r t k l (by omega) ht (by omega) hl
  rw [keySum_gap,gap,gap,add_add_add_comm,← CharTwo.sub_eq_add] at e
  exact sub_eq_zero.mp e

theorem rank_final [CharP K 2] (_ha : 3 ≤ a) (_hd : 3 ≤ d) :
    Module.finrank K (stage D b c (fun i j k l => ColumnHit K d a 2 k i l j)) ≤
      Module.finrank K (Harborth.EvenScalar.Grid.space D b c) := by
  let W := stage D b c (fun i j k l => ColumnHit K d a 2 k i l j)
  let f : W →ₗ[K] space D b c := (extendCell.comp W.subtype).codRestrict (space D b c)
    (fun A => finalFits D b c A A.property)
  exact LinearMap.finrank_le_finrank_of_injective (f:=f)
    (fun _ _ eq => Subtype.ext (inj_extend (congrArg Subtype.val eq)))

#print axioms rank_final
end
end Harborth.EvenStage.OrderOne.Shift
