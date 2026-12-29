import EightSwitchQuad
namespace Harborth.EvenStage.Eight
open Harborth.PoleCoefficients Harborth.Paper1 Finset
noncomputable section
variable {K : Type} [Field K] {m n a d L : ℕ}
variable [CharP K 2] (D : Data K (2*m+1) 8) (η : Fin 8 → Fin (2*m+1) → Bool)
    (r : Fin (2*m+1)) (t : Fin 8)

def delta (p) := valBit K (η t p) - valBit K (η t r)

lemma switch_lift (p i q j) (ne : i ≠ j) :
    lift (switch D η).matrix (root r t) p i q j = lift D.matrix (root r t) p i q j +
      correction t (delta (K:=K) η r t) p i q j := by
  rw [lift_root,lift_root,switch_matrix,switch_matrix,switch_matrix]
  by_cases h : j = t
  · subst j; simp [ne,correction,delta]; ring
  · simp [ne,h,Ne.symm h,correction]

lemma switch_quad (F : Func K) (diag : ∀ u s y, F u s u y = 0) :
    (switch D η).quad (lift (switch D η).matrix (root r t)) F =
      D.quad (lift D.matrix (root r t)) F + D.quad (correction t (delta (K:=K) η r t)) F := by
  simp only [Data.quad,LinearMap.coe_mk,AddHom.coe_mk,← sum_add_distrib]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ =>
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases eq : i = j
  · subst j; simp only [diag,mul_zero,add_zero]
  rw [switch_lift D η r t p i q j eq,mul_add,add_mul]
  rfl

#print axioms switch_quad
end
end Harborth.EvenStage.Eight
