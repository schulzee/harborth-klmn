import CubicMomentPath

/-! Use successive tier keys to move one or two powers across the row
slots, so the first row degree remains at most nine. -/
namespace Harborth.BasePaper.Spoke.Cubic
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage Finset
noncomputable section
variable {K : Type} [Field K]

variable [CharP K 2] (D : EvenStage.Data K 11 8) (C : Coeff K 5 4 3)

lemma shift (keys : D.Keys 1 C) (p q k l c : ℕ)
    (hc : c ≤ 1) (hp : p+c ≤ 4) (hq : q+c ≤ 4) (hk : k+c ≤ 5) (hl : l ≤ 5+c) :
    D.quad D.lift (traceInput (eval C) p q (k+1) l) =
      D.quad D.lift (traceInput (eval C) p q k (l+1)) := by
  let F (a b : ℕ) := D.quad D.lift (fun u s v y =>
    eval C u s v y * (s+y)*s^k*y^l*(u^a*v^b))
  have step (a b : ℕ) (ha : a+c < 4) (hb : b+c < 4) : F (a+1) b = F a (b+1) := by
    rw [← sub_eq_zero,CharTwo.sub_eq_add,← keys c (by omega) a b k l ha (by omega) (by omega) (by omega)]
    simp only [F,EvenStage.Data.quad,LinearMap.coe_mk,AddHom.coe_mk,EvenStage.Data.key,
      EvenStage.moment,EvenStage.Data.strip,mul_sum,← sum_add_distrib,CharTwo.sub_eq_add]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have move (m a b : ℕ) (ha : a+m+c ≤ 4) (hb : b+m+c ≤ 4) : F (a+m) b = F a (b+m) := by
    induction m generalizing b with
    | zero => rfl
    | succ m ih =>
      rw [← Nat.add_assoc,step (a+m) b (by omega) (by omega),ih (b+1) (by omega) (by omega),
        show b+1+m = b+(m+1) by omega]
  have eq : F p q = F q p := by
    rcases le_total p q with h|h
    · simpa only [show p+(q-p) = q by omega] using (move (q-p) p p (by omega) (by omega)).symm
    · simpa only [show q+(p-q) = p by omega] using move (p-q) q q (by omega) (by omega)
  rw [← sub_eq_zero,← sub_self (F q p),CharTwo.sub_eq_add,CharTwo.sub_eq_add]
  conv_rhs => lhs; rw [← eq]
  unfold F
  rw [← map_add,← map_add]
  apply congrArg (D.quad D.lift)
  funext u s v y
  simp only [traceInput,Pi.add_apply,pow_succ]
  ring

#print axioms shift
end
end Harborth.BasePaper.Spoke.Cubic
