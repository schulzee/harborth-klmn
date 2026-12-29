import EvenStageShape
import EvenStageCaps

/-! Card 202, Theorem A. Interface from Lemma 4, column-first order. -/
namespace Harborth.EvenStage.OrderOne
open Harborth.Paper1 Harborth.Paper2 Harborth.Two Polynomial
noncomputable section
variable {K : Type} [Field K] {a d : ℕ}

/-- The outer polynomial variable is Y and the inner one is s. -/
def W (P : Table K d d) : Func K := fun u s v y =>
  evalBiv (fun f g => ((P f g).eval (C y)).eval s) u v

def coeff (P : Table K d d) (f : Fin (d+1)) (e : ℕ) (g : Fin (d+1)) (h : ℕ) :=
  ((P f g).coeff h).coeff e

def Translated (a : ℕ) (P : Table K d d) :=
  ∀ f e g h, coeff P f e g h ≠ 0 →
    colFirst 1 ((f.val:ℤ)-d+1) ((e:ℤ)-a+1) ((g.val:ℤ)-d+1) ((h:ℤ)-a+1)

def Alt (P : Table K d d) :=
  (∀ f e g h, coeff P f e g h = coeff P g h f e) ∧
  (∀ f e, coeff P f e f e = 0)

def TranslatedMember (D : Data K (2*a) (2*d)) (b : Fin (2*a)) (c : Fin (2*d))
    (P : Table K d d) :=
  Translated a P ∧ Alt P ∧ Crossed D (W P) ∧ InitialKeys a d (Ftest D b c (W P))

lemma W_row (P : Table K d d) (x u v : K) :
    W P u x v x = evalBiv (row P x) u v := by
  unfold W row
  congr 1
  funext f g
  have h := eval₂_at_apply (p:=P f g) (evalRingHom x) X
  have h' := eval₂_at_apply (p:=P f g) (evalRingHom x) (C x)
  simp only [coe_evalRingHom,eval_X,eval_C] at h h'
  exact h'.symm.trans h

#print axioms W_row
end
end Harborth.EvenStage.OrderOne

