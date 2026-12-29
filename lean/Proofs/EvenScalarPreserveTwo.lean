import EvenTranslateStage
namespace Harborth.EvenStage.OrderOne.Shift
open Polynomial
noncomputable section
variable {K : Type} [Field K]

lemma preserve_two [CharP K 2] {a d : ℕ} {D : Data K (2*a) (2*d)}
    {b : Fin (2*a)} {c : Fin (2*d)} {ι : Type} [Fintype ι]
    {F : ι → Func K} {G : Func K} (h : ∀ j, Tests D b c (F j))
    (φ : K →+* Fr K) (x y : Fr K)
    (hx : ∀ i, φ (D.x i) = base (D.x i) + x) (hu : ∀ i, φ (D.u i) = base (D.u i) + y)
    (P : Ix a d → K[X]) (N : ℕ) (scale : ι → Fr K)
    (eval : ∀ i, atIndex D G i = (P i).coeff N)
    (he : ∀ i, inc (P i) = ∑ j, scale j * φ (atIndex D (F j) i)) : Tests D b c G := by
  constructor
  · intro p i q j pn ineq bit
    let t : Ix a d := (p,i,q,j)
    have eq (z : ι) : atIndex D (F z) t = 0 := (h z).1 _ _ _ _ pn ineq bit
    have z : P t = 0 := by
      apply inc_inj
      simp only [he,eq,map_zero,mul_zero,Finset.sum_const_zero]
    exact (eval t).trans (by rw [z,coeff_zero])
  · intro m hm r t k l hr ht hk hl
    have poly : ∑ i, C (mult D b c r t k l i) * P i = 0 := by
      apply inc_inj
      simp only [map_sum,map_mul,he,map_zero,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro j _
      have pull := pull_keys D b c (F:=F j) φ x y hx hu r t k l
        (fun r' hr' t' ht' k' hk' l' hl' =>
          (h j).2 _ hm _ _ _ _ (by omega) (by omega) (by omega) (by omega))
      rw [← mul_zero (scale j),← pull,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change base (mult _ _ _ _ _ _ _ _) * _ = _
      simp only [mult,map_mul,map_pow,atIndex]
      ring
    have z := congrArg (fun p : K[X] => p.coeff N) poly
    simp only [finsetSum_coeff,coeff_C_mul,coeff_zero] at z
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) z
    exact congrArg (fun x => mult D b c r t k l i * x) (eval i)

#print axioms preserve_two
end
end Harborth.EvenStage.OrderOne.Shift
