import EvenStageReduction

/-! Card 202, §4, equation (11). On a completed stage the horizontal
square vanishes. Differentiating first on the columns and then on the
rows gives the ordinary strip tests. -/
namespace Harborth.EvenStage.OrderOne
open Harborth.Paper1 Harborth.Paper2
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d k l q : ℕ}
  {x : Fin (2*a) → K} {u : Fin (2*d) → K}

def probe (x : Fin (2*a) → K) (u : Fin (2*d) → K)
    (Y : Mask K a d) (q k l : ℕ) :=
  ∑ b, ∑ c, ∑ i, powerWeight x b c k l * (lagWt u i * u i ^ q * Y b c i)

lemma odd_weight (hu : Function.Injective u) (B : Axis u x d q)
    (hq : q < d) (i : Fin (2*d)) :
    B.E (lagWt u i) = (lagWt u i * u i ^ q)^2 := by
  rw [weight_derivative hu (by omega : 2*q+1 ≤ 2*d) B.E B.odd,Nat.cast_add,Nat.cast_mul,
    CharP.cast_eq_zero K 2,Nat.cast_one,zero_mul,zero_add,Nat.add_sub_cancel,
    if_neg (by omega : 2*q+1 ≠ 2*d),mul_comm 2 q,pow_mul]
  ring

lemma row_diff (hx : Function.Injective x) (A : Axis x u k l)
    (hk : k ≤ a) (hl : l < a) (b c : Fin (2*a)) (y : K) :
    A.E (A.D (factor x b c * y^2)) = (powerWeight x b c k l * y)^2 := by
  rw [A.D.leibniz,deriv_square,smul_zero,zero_add,smul_eq_mul,A.E.leibniz,deriv_square,
    A.eval hx (by omega) (by omega),smul_zero,add_zero,smul_eq_mul]
  ring

lemma equation_eleven (hx : Function.Injective x) (hu : Function.Injective u)
    (A : Axis x u l k) (B : Axis u x d q)
    (Y : Mask K a d) (hz : horizontalSq x u Y = 0)
    (hq : q < d) (hk : k < a) (hl : l ≤ a) : probe x u Y q k l = 0 := by
  have e := congrArg (fun z => A.E (A.D (B.E z))) hz
  simp only [horizontalSq,map_sum,map_zero] at e
  apply square_injective
  rw [zero_pow (by decide : 2 ≠ 0),← e]
  simp only [probe,CharTwo.sum_sq]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun i _ => ?_
  rw [B.E.leibniz,deriv_square,smul_zero,zero_add,B.E.leibniz,factor_constant B.E B.offE,
    odd_weight hu B hq,smul_zero,add_zero,smul_eq_mul,smul_eq_mul,
    show Y b c i ^ 2 * (factor x c b * (lagWt u i * u i ^ q)^2) =
      factor x c b * (lagWt u i * u i ^ q * Y b c i)^2 by ring,
    row_diff hx A hl hk]
  unfold powerWeight; ring

omit [CharP K 2] in
lemma squares_zero (T : Fin (2*a) → Tournament (Fin (2*d)))
    (f : Fin (2*a) → Tri K (2*d)) (Y : Mask K a d)
    (sq : Tri.S T x u f = horizontalSq x u Y)
    (empty : ∀ b v w, Tri.value (f b) v w = 0) :
    horizontalSq x u Y = 0 := by
  rw [← sq]; simp [Tri.S,Tri.rowSq,empty]

#print axioms equation_eleven
end
end Harborth.EvenStage.OrderOne

