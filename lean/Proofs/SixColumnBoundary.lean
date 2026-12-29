import SixColumnProof
import EvenStagePath
namespace Harborth.SixColumn
open Harborth.EvenStage
noncomputable section
variable {K : Type} [Field K] {n : ℕ} {W : Nodes K n} {C P : Grid n K}

def perm (C : Grid n K) : Pairing K n 6 := fun r i t j => C r t i j

def CycSym (C : Grid n K) :=
  ∀ A B, cyclic A → bil (perm C) A B = bil (perm C) B A

lemma bil_flip (C : Grid n K) (A B : EdgeVec K n 6) :
    bil (perm (flip C)) A B = bil (perm C) B A := by
  simp only [bil,perm,flip,Finset.mul_sum]
  rw [Finset.sum_comm_cycle]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm_cycle]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

lemma sym_cyclic [CharP K 2] (swap : ∀ r t i j, C r t i j + C t r j i =
    (if r=t then 1 else 0) + (if i=j then 1 else 0)) : CycSym C := by
  intro A B ha
  rw [← bil_flip C A B,← CharTwo.add_eq_zero]
  simp only [bil,perm,flip,← Finset.sum_add_distrib,← mul_add,← add_mul,swap]
  simp only [add_mul,
    ite_mul,one_mul,zero_mul]
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true,
    Finset.sum_ite_irrel,Finset.sum_const_zero,mul_add]
  apply CharTwo.add_eq_zero.mpr
  simp only [← Finset.sum_mul,ha.1,zero_mul,Finset.sum_const_zero]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,ha.2,zero_mul,Finset.sum_const_zero]

lemma bil_mon (W : Nodes K n) (C : Grid n K) (c : K) (f g e h : ℕ) :
    total W C (mon W c f g e h) =
    c * bil (perm C) (EvenStage.mon W.s W.u f e) (EvenStage.mon W.s W.u g h) := by
  simp only [total,mon,bil,perm,EvenStage.mon,Finset.mul_sum,wt]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

def Compatible (C P : Grid n K) :=
  ∀ A B, cyclic A ∨ cyclic B → bil (perm C) A B =
    bil (perm P) A B + bil (perm P) B A

lemma compatible (ho : orthogonal (perm C)) (hs : CycSym C) {L : Pairing K n 6}
    (hp : Path L) (lifted : perm P = lift (perm C) L) : Compatible C P := by
  intro A B h
  rw [lifted]
  rcases h with h|h
  · rw [lift_left hp _ _ h,lift_right ho hp _ _ h,zero_add,hs A B h]
  · rw [lift_right ho hp _ _ h,lift_left hp _ _ h,add_zero]

lemma Compatible.split (h : Compatible C P) (W : Nodes K n) : Split W C P := by
  intro c f g e l b
  rw [bil_mon,bil_mon,bil_mon,bil_flip,h, mul_add]
  exact b.imp (fun h => mon_cyclic W.hs W.hu h.1 h.2) (fun h => mon_cyclic W.hs W.hu h.1 h.2)
end
end Harborth.SixColumn
