import EvenStageNeighbour
import EvenStageCommonMask
/-! Theorem C for an auxiliary star. Only orthogonality on the
extension and its restriction to the old edges enter the proof. -/
namespace Harborth.EvenScalar.Grid
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage
noncomputable section
variable {K : Type} [Field K] {a d m n : ℕ}

def diff (E : Pairing K m n) (r k b : Fin m) (i j : Fin n) :=
  E r i b j - E r i r j - (E k i b j - E k i r j)

lemma diff_split {E : Pairing K m n} (ho : orthogonal E) (r k b : Fin m) (o i j : Fin n) :
    diff E r k b i j = diff E r k b i o + (diff E r k b o j - diff E r k b o o) := by
  have e := ho _ _ (four_closed r k i o) (four_closed b r j o)
  have left (U : EdgeVec K m n) :
      bil E (four K r k i o) U = bil E (unit r i) U - bil E (unit r o) U -
        (bil E (unit k i) U - bil E (unit k o) U) := by
    simp [bil,four,sub_mul,Finset.sum_sub_distrib]
  rw [left] at e
  simp only [unit_bil,four,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib] at e
  simp [unit,ite_and,mul_ite,Finset.sum_ite_irrel] at e
  unfold diff
  linear_combination e

structure Auxiliary (D : Data K (2*a) (2*d)) where
  E : Pairing K (2*a+1) (2*d)
  orth : orthogonal E
  restriction : ∀ b i r j, D.matrix b i r j = E b.succ i r.succ j
  orders : RowOrders (fun i b j => E 0 i b.succ j)

namespace Auxiliary
variable {D : Data K (2*a) (2*d)} (A : Auxiliary D)

def correction (r : Fin (2*a)) (i j : Fin (2*d)) :=
  A.E r.succ i r.succ j - A.E 0 i r.succ j

def corrected (r : Fin (2*a)) (o : Fin (2*d)) :
    RowOrders (commonShift (OrderOne.Vmask D r) (A.correction r)) where
  I := A.orders.I
  thin := A.orders.thin
  L := A.orders.L
  outside := A.orders.outside
  ord := A.orders.ord
  clean := by
    intro b
    obtain ⟨X,Y,h⟩ := A.orders.clean b
    let C := diff A.E r.succ 0 b.succ
    refine ⟨fun i => X i + C i o,fun j => Y j + (C o j - C o o),?_⟩
    intro i j ne
    have e : C i j = C i o + (C o j - C o o) := diff_split A.orth _ _ _ _ _ _
    have f : A.E 0 i b.succ j = A.orders.L b i j + X i + Y j := h i j ne
    unfold commonShift OrderOne.Vmask correction
    rw [A.restriction]
    unfold C diff at e ⊢
    linear_combination e + f
end Auxiliary

variable (ha : 3 ≤ a) (hd : 3 ≤ d)
variable {D : Data (Joint (2*a) (2*d)) (2*a) (2*d)}
variable (hx : D.x = rows _ _) (hu : D.u = cols _ _)
variable (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
variable {P : Pairing (Joint (2*a) (2*d)) (2*a) (2*d)} (hp : Path P)
local instance auxTwo (m n : ℕ) : CharP (Joint m n) 2 := charP_genField_zmod2 (m+n)
include ha hd hx hu ho adj hp

theorem theorem_C_aux (h : Nonempty (Auxiliary D) ∨ Nonempty (Auxiliary D.transpose)) :
    (D.along P).space a d 2 0 = ⊥ := by
  let r : Fin (2*a) := ⟨0,by omega⟩
  let t : Fin (2*d) := ⟨0,by omega⟩
  let _ := infinite_joint (d:=d) ha
  rcases h with h | h <;> obtain ⟨A⟩ := h
  · apply (compare_original ha hd hx hu r t).zero ho hp
    apply eq_bot_iff.mpr
    intro J hJ
    exact Solution.common_ordered _ ha hd ho adj (independent ha hd D hx hu)
      (independent_cols ha hd D hu) (show Solution D r t J from hJ) (A.corrected r t)
  apply Comparison.bot_swap ho hp (compare_dual ha hd hx hu r t)
  apply eq_bot_iff.mpr
  intro J hJ
  exact Solution.common_ordered _ hd ha (orth_dual ho) (adj_dual adj) (independent_dual ha hd D hx hu)
    (cols_dual ha hd D hx) (show Solution D.transpose t r J from hJ) (A.corrected t r)

#print axioms theorem_C_aux
end
end Harborth.EvenScalar.Grid
