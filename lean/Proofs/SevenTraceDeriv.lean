import SevenTraceDefs

/-! Odd number of rows. Reversing the two differentiation orders on
the row axis supplies the missing top pair (a,a) as well. -/
namespace Harborth.EvenStage
open Harborth.Paper1 Harborth.Paper2
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {m n k l p q : ℕ}
  {x : Fin m → K} {u : Fin n → K}

lemma Axis.odd_first (A : Axis x u k l) (hx : Function.Injective x) (hl : 2*l+1 ≤ m)
    (i j : Fin m) :
    A.E (factor x i j) = lagWt x i * x i * (lagWt x j * x j ^ l)^2 := by
  have dz (r) : A.E (lagWt x r) = lagWt x r ^ 2 * x r ^ (2*l) +
      (if 2*l+1=m then 1 else 0 : K) * lagWt x r := by
    rw [weight_derivative hx hl A.E A.odd,Nat.cast_add,Nat.cast_mul,Nat.cast_one,
        CharP.cast_eq_zero K 2,zero_mul,zero_add,one_mul,Nat.add_sub_cancel]
  rw [factor,A.E.leibniz,A.E.leibniz,dz,dz,A.odd]
  simp only [smul_eq_mul]
  ring_nf
  simp [show (2:K) = 0 from by simpa using CharP.cast_eq_zero K 2]

lemma Axis.odd_row (A : Axis x u k l) (hx : Function.Injective x)
    (hk : 2*k < m) (hl : 2*l+1 ≤ m) (i j : Fin m) :
    A.D (A.E (factor x i j)) = (powerWeight x i j k l)^2 := by
  have dz : A.D (lagWt x i) = 0 := by
    rw [weight_derivative hx hk.le A.D A.even,Nat.cast_mul,CharP.cast_eq_zero K 2,
      if_neg hk.ne]; simp
  rw [A.odd_first hx hl,A.D.leibniz,deriv_square,smul_zero,zero_add,A.D.leibniz,
    A.even,dz,smul_zero,add_zero]
  simp only [smul_eq_mul,powerWeight]
  ring

lemma odd_paired (A : Axis x u k l) (B : Axis u x p q)
    (hx : Function.Injective x) (hu : Function.Injective u)
    (hk : 2*k < m) (hl : 2*l+1 ≤ m) (hp : 2*p ≤ n) (hq : 2*q+1 < n)
    (i j : Fin m) (b c : Fin n) (y : K) :
    B.E (B.D (A.D (A.E (factor x i j * factor u b c * y^2)))) =
      (powerWeight u b c p q * (powerWeight x i j k l * y))^2 := by
  have e : A.D (A.E (factor x i j * factor u b c * y^2)) =
      factor u b c * (powerWeight x i j k l * y)^2 := by
    rw [A.E.leibniz,deriv_square,smul_zero,zero_add,A.E.leibniz,
      factor_constant A.E A.offE,smul_zero,zero_add,smul_eq_mul,smul_eq_mul,
      A.D.leibniz,deriv_square,A.D.leibniz,factor_constant A.D A.offD,
      A.odd_row hx hk hl,smul_zero,smul_zero,add_zero,add_zero,smul_eq_mul,smul_eq_mul]
    ring
  rw [e,B.D.leibniz,deriv_square,smul_zero,zero_add,smul_eq_mul,
    B.E.leibniz,deriv_square,B.eval hu hp hq,smul_zero,add_zero,smul_eq_mul]
  ring

theorem odd_derivatives (A : Axis x u k l) (B : Axis u x p q)
    (hx : Function.Injective x) (hu : Function.Injective u)
    (hk : 2*k < m) (hl : 2*l+1 ≤ m) (hp : 2*p ≤ n) (hq : 2*q+1 < n)
    (R : RowArray K m n) (Y : EdgeArray K m n)
    (e : rawS x u R = initialSquare x u Y) :
    rawZ x u R p q (k+l) = rawF x u Y p q k l + rawF x u Y q p k l := by
  apply square_injective
  have z : B.E (B.D (A.D (A.E (rawS x u R)))) = rawZ x u R p q (k+l) ^ 2 := by
    simp only [rawS,rawZ,map_sum,odd_paired A B hx hu hk hl hp hq,CharTwo.sum_sq]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    unfold powerWeight
    rw [pow_add]; ring
  rw [← z,e]
  have flip (c b) : powerWeight u c b p q = powerWeight u b c q p := by
    unfold powerWeight; ring
  simp only [initialSquare,rawF,map_sum,map_add,odd_paired A B hx hu hk hl hp hq,
    CharTwo.add_sq,CharTwo.sum_sq,Finset.sum_add_distrib,flip]

#print axioms odd_derivatives
end
end Harborth.EvenStage
