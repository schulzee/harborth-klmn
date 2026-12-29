import EvenTranslateMoments
import EvenTranslateLead
namespace Harborth.EvenStage.OrderOne.Shift
open Polynomial
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] {m n : ℕ}

variable {a d : ℕ} {D : Data K (2*a) (2*d)} {b : Fin (2*a)} {c : Fin (2*d)}
def atIndex (D : Data K (2*a) (2*d)) (F : Func K) (i : Ix a d) :=
  F (D.u i.2.1) (D.x i.1) (D.u i.2.2.2) (D.x i.2.2.1)

def mult (D : Data K (2*a) (2*d)) (b : Fin (2*a)) (c : Fin (2*d))
    (r t k l : ℕ) (i : Ix a d) :=
  ku D b c i * (D.u i.2.1)^r * (D.u i.2.2.2)^t * (D.x i.1)^k * (D.x i.2.2.1)^l

lemma preserve [CharP K 2] {F G : Func K} (h : Solves D b c F)
    (φ : K →+* Fr K) (x y : Fr K)
    (hx : ∀ i, φ (D.x i) = base (D.x i) + x) (hu : ∀ i, φ (D.u i) = base (D.u i) + y)
    (P : Ix a d → K[X]) (N : ℕ) (scale : Fr K)
    (eval : ∀ i, atIndex D G i = (P i).coeff N)
    (he : ∀ i, inc (P i) = scale * φ (atIndex D F i)) : Solves D b c G := by
  constructor
  · intro p i q j pn ineq bit
    let t : Ix a d := (p,i,q,j)
    have eq : atIndex D F t = 0 := h.1 _ _ _ _ pn ineq bit
    have z : P t = 0 := by
      apply inc_inj
      rw [he,eq,map_zero,mul_zero,map_zero]
    exact (eval t).trans (by rw [z,coeff_zero])
  · intro m hm r t k l hr ht hk hl
    rw [← keySum_gap]
    have pull := pull_keys D b c (F:=F) φ x y hx hu r t k l
      (fun r' hr' t' ht' k' hk' l' hl' => by
        rw [keySum_gap]; exact h.2 _ hm _ _ _ _ (by omega) (by omega) (by omega) (by omega))
    have poly : ∑ i, C (mult D b c r t k l i) * P i = 0 := by
      apply inc_inj
      rw [map_sum,map_zero,← mul_zero scale,← pull,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul,he]
      change base (mult _ _ _ _ _ _ _ _) * _ = _
      simp only [mult,map_mul,map_pow,atIndex]
      ring
    have z := congrArg (fun p : K[X] => p.coeff N) poly
    simp only [finsetSum_coeff,coeff_C_mul,coeff_zero] at z
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) z
    exact congrArg (fun x => mult D b c r t k l i * x) (eval i)

#print axioms preserve
end
end Harborth.EvenStage.OrderOne.Shift
