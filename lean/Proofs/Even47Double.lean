import Even47Rect
import Even47CellRank

namespace Harborth.Even47.BipTable
open Finset Module Harborth.EvenStage.Positive.Filtration
noncomputable section
variable {C K : Type} [Fintype C] [DecidableEq C] {a : ℕ}
variable (B : BipTable a C)

def oneWay (i j : C) : ℤ :=
  ↑(univ.filter fun z : A a × A a => z.1 < z.2 ∧ B.R (z.1,i) (z.2,j) = 1).card

def count : ℤ := ∑ i, ∑ j, if i = j then 0 else B.oneWay i j

theorem two_way {i j : C} (h : i ≠ j) :
    (B.cells.hits i j).card = B.oneWay i j + B.oneWay j i := by
  unfold Cells.hits oneWay
  rw [card_filter]
  simp only [card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,cells]
  conv_rhs => rhs; rw [← (Equiv.prodComm (A a) (A a)).sum_comp]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨p,q⟩ _
  simp only [Equiv.prodComm_apply,Prod.swap_prod_mk]
  by_cases e : p = q
  · simp [e]
  have g := B.separate i j p q h e
  rcases lt_or_gt_of_ne e with u|u <;> by_cases f : B.R (q,j) (p,i) = 1 <;> simp [e,u,not_lt.mpr u.le,g,f]

variable [Field K] [CharP K 2] [Algebra F K] (x : A a → K)
theorem total (ha : 2 ≤ a) (hx : AlgebraicIndependent F x) (b : C) :
    (Fintype.card C : ℤ)*(Fintype.card C-1)*(Fintype.card (BoxIndex a) : ℤ) ≤
      2*B.count + ∑ i, ∑ j, (finrank K ↥(B.cells.U x b j ⊓ B.cells.V x b i) : ℤ) := by
  let c (i j : C) : ℤ := if i = j then 0 else B.oneWay i j
  let r : ℤ := Fintype.card (BoxIndex a)
  have diag : (∑ i : C, ∑ j : C, if i = j then 0 else r) =
      (Fintype.card C : ℤ)*(Fintype.card C-1)*r := by
    simp_rw [show ∀ i j : C, (if i = j then 0 else r) = r - (if i = j then r else 0)
      from fun i j => by split <;> simp,sum_sub_distrib]
    simp
    ring
  rw [← diag,two_mul,show B.count = ∑ i, ∑ j, c i j from rfl]
  conv_rhs => lhs; rhs; rw [sum_comm]
  simp only [← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases e : i = j
  · simp [c,e]
  simp only [c,e,Ne.symm e,if_false]
  rw [← B.two_way e,add_comm]
  unfold r
  exact_mod_cast B.cells.cost x ha hx b i j

#print axioms total
end
end Harborth.Even47.BipTable
