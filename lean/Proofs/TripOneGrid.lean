import TripOneAlgebra
import TripStars

namespace Harborth.TripArc.One
open Harborth.Two Harborth.Ribbon Harborth.Upper
open scoped Classical
noncomputable section
variable {m n : ℕ}

def left (i : Row m) : V 1 (m+1) (n+1) :=
  Fin.cases (.inl 0) (fun j => .inr (.inl j)) i
def right (i : Row n) : V 1 (m+1) (n+1) :=
  Fin.cases (.inl 0) (fun j => .inr (.inr j)) i

theorem left_inj : Function.Injective (left (m:=m) (n:=n)) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [left]

theorem right_inj : Function.Injective (right (m:=m) (n:=n)) := by
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [right]

theorem diff {i : Row m} {j : Row n} (h : (i,j) ≠ (0,0)) :
    color (left (n:=n) i) ≠ color (right (m:=m) j) := by
  cases i using Fin.cases <;> cases j using Fin.cases <;> simp [left,right,color] at *

theorem apart {i : Row m} {j : Row n} (h : (i,j) ≠ (0,0)) :
    left (n:=n) i ≠ right (m:=m) j := fun t => diff h (congrArg color t)

variable (P : Stars 1 (m+1) (n+1))

def path (e : Cell m n) := if e = (0,0) then [] else P.pieces (left e.1) (right e.2)

theorem walks (e : Cell m n) : Walk (P.pos (left e.1)) (P.pos (right e.2)) (path P e) := by
  unfold path
  split
  · subst e; exact .nil _
  · rename_i h
    exact P.path _ _ (diff h)

def score (e f : Cell m n) :=
  if e.1 ≠ f.1 ∧ e.2 ≠ f.2 ∧ (e.1,f.2) ≠ (0,0) ∧ (f.1,e.2) ≠ (0,0)
    then number (path P e) (path P f) % 2 else 0

theorem score_symm (e f : Cell m n) : score P e f = score P f e := by
  unfold score
  rw [number_symm]
  congr 1
  exact propext ⟨fun h => ⟨h.1.symm,h.2.1.symm,h.2.2.2,h.2.2.1⟩,
    fun h => ⟨h.1.symm,h.2.1.symm,h.2.2.2,h.2.2.1⟩⟩

def slot : Edge 1 (m+1) (n+1) → Cell m n
  | .inl (_,i) => (i.succ,0)
  | .inr (.inl (i,j)) => (i.succ,j.succ)
  | .inr (.inr (j,_)) => (0,j.succ)

theorem sum_slots (f : Cell m n → ℕ) (h : f (0,0) = 0) :
    (∑ e, f e) = ∑ e, f (slot e) := by
  rw [Fintype.sum_prod_type, Fin.sum_univ_succ]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_unique, slot]
  rw [Fin.sum_univ_succ, h, zero_add]
  simp_rw [Fin.sum_univ_succ (n:=n+1)]
  rw [Finset.sum_add_distrib]
  omega

lemma path_slot (e : Edge 1 (m+1) (n+1)) :
    path P (slot e) = P.pathOf e ∨ path P (slot e) = (P.pathOf e).reverse := by
  rcases e with ⟨i,j⟩|⟨i,j⟩|⟨j,i⟩
  · fin_cases i
    right
    simp [path,slot,left,right,Stars.pathOf,ends]
    exact P.rev _ _ (by simp [color])
  · left
    simp [path,slot,left,right,Stars.pathOf,ends]
  · fin_cases i
    right
    simp [path,slot,left,right,Stars.pathOf,ends]
    exact P.rev _ _ (by simp [color])

theorem slot_sep (e f : Edge 1 (m+1) (n+1)) :
    ((slot e).1 ≠ (slot f).1 ∧ (slot e).2 ≠ (slot f).2 ∧
      ((slot e).1,(slot f).2) ≠ (0,0) ∧ ((slot f).1,(slot e).2) ≠ (0,0)) ↔
    Upper.Separate e f := by
  rcases e with ⟨i,j⟩|⟨i,j⟩|⟨j,i⟩ <;> rcases f with ⟨k,l⟩|⟨k,l⟩|⟨l,k⟩ <;>
    simp [slot,Upper.Separate,ends,Ne.symm (Fin.succ_ne_zero _)]
  all_goals first | exact Subsingleton.elim _ _ | exact fun h => (h (Subsingleton.elim _ _)).elim | exact fun _ => Subsingleton.elim _ _

theorem score_slot (e f : Edge 1 (m+1) (n+1)) :
    score P (slot e) (slot f) = P.wt e f := by
  unfold score Stars.wt
  simp only [slot_sep]
  rcases path_slot P e with a|a <;> rcases path_slot P f with b|b <;>
    simp [a,b,number]

theorem score_zero (e : Cell m n) : score P (0,0) e = 0 := by
  simp [score,path,number]

theorem score_sum : (∑ e, ∑ f, score P e f) / 2 = P.cr := by
  unfold Stars.cr
  rw [sum_slots _ (by simp [score_zero])]
  congr 1
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [sum_slots _ (by rw [score_symm,score_zero])]
  exact Finset.sum_congr rfl fun f _ => score_slot P e f

#print axioms score_sum
end
end Harborth.TripArc.One
