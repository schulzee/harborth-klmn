import CollisionEquivIndex

namespace Harborth.Collision
open MvPolynomial Finset
noncomputable section
variable {K : Type} [Field K]

lemma exp_prod {R : Type} [CommMonoid R] (m : Exp) (g : Fin 4 → R) :
    m.prod (fun i k => g i ^ k) =
      g 0 ^ m 0 * (g 1 ^ m 1 * (g 2 ^ m 2 * g 3 ^ m 3)) := by
  rw [Finsupp.prod_fintype _ _ (by simp)]
  simp only [Fin.prod_univ_succ,Finset.univ_eq_empty,prod_empty,mul_one]
  rfl

lemma swap_monomial (m : Exp) (c : K) :
    swapSlots (monomial m c) = monomial (reverseExp m) c := by
  rw [swapSlots,aeval_monomial,monomial_eq,exp_prod,exp_prod]
  change (C c : Poly K) * (X 2 ^ m 0 * (X 3 ^ m 1 * (X 0 ^ m 2 * X 1 ^ m 3))) =
    C c * (X 0 ^ m 2 * (X 1 ^ m 3 * (X 2 ^ m 0 * X 3 ^ m 1)))
  ring

lemma fold_monomial (m : Exp) (c : K) :
    diagonal (monomial m c) = monomial (foldExp m) c := by
  rw [diagonal,aeval_monomial,monomial_eq,exp_prod,exp_prod]
  change (C c : Poly K) * (X 0 ^ m 0 * (X 1 ^ m 1 * (X 0 ^ m 2 * X 1 ^ m 3))) =
    C c * (X 0 ^ (m 0+m 2) * (X 1 ^ (m 1+m 3) * (X 2 ^ 0 * X 3 ^ 0)))
  ring

lemma swap_coeff (J : Poly K) (m : Exp) :
    coeff (reverseExp m) (swapSlots J) = coeff m J := by
  conv_lhs => rw [as_sum J]
  rw [map_sum,coeff_sum]
  simp only [swap_monomial,coeff_monomial]
  have hinj : Function.Injective reverseExp := Function.LeftInverse.injective reverse_reverse
  simp only [hinj.eq_iff,sum_ite_eq']
  split
  · rfl
  next h => exact (not_ne_iff.mp (mt mem_support_iff.mpr h)).symm

lemma diagonal_inj {m n : Exp} (hm : m 0 = m 2 ∧ m 1 = m 3)
    (hn : n 0 = n 2 ∧ n 1 = n 3) (e : foldExp m = foldExp n) : m = n := by
  have x : m 0 + m 2 = n 0 + n 2 := congrArg (· 0) e
  have y : m 1 + m 3 = n 1 + n 3 := congrArg (· 1) e
  rw [← quad_eta m,← quad_eta n]
  congr 1 <;> omega

lemma diag_support_zero {J : Poly K}
    (h : ∀ m ∈ J.support, m 0 = m 2 ∧ m 1 = m 3) (z : diagonal J = 0) :
    J = 0 := by
  apply MvPolynomial.ext
  intro m
  rw [coeff_zero]
  by_contra ne
  have hm := mem_support_iff.mpr ne
  have e := congrArg (coeff (foldExp m)) z
  rw [coeff_zero,as_sum J,map_sum,coeff_sum,sum_eq_single_of_mem m hm] at e
  · exact ne (by simpa [fold_monomial] using e)
  · intro n hn nm
    rw [fold_monomial,coeff_monomial,if_neg (fun eq => nm (diagonal_inj (h n hn) (h m hm) eq))]

#print axioms diag_support_zero
end
end Harborth.Collision
