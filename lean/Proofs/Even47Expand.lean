import Even47Quotient
namespace Harborth.Even47.Limits
open Polynomial Finset
noncomputable section
variable {k : Type} [Field k] {n j : ℕ}

theorem eval_width {R : Type} [CommRing R] (p : R[X]) (x : R)
    (h : ∀ b, n ≤ b → p.coeff b = 0) :
    p.eval x = ∑ b : Fin n, p.coeff b.val * x ^ b.val := by
  by_cases z : p = 0
  · simp [z]
  have hn : p.natDegree < n := by
    by_contra! le
    exact leadingCoeff_ne_zero.mpr z (h _ le)
  rw [Fin.sum_univ_eq_sum_range (fun b => p.coeff b * x ^ b),eval_eq_sum_range' hn]

theorem expand {f : Fin (n-j) → Fin n → k} {Q : Polynomial k[X]}
    (e : bi f = (X+C X)*Q) (cut : ∀ i (t : Fin n), n ≤ t.val+3 → f i t = 0) (x y : k) :
    (∑ i, ∑ b, y ^ i.val * x ^ b.val * f i b) =
    (x+y) * ∑ b : Fin (n-4), ∑ i : Fin (n-j),
      (Q.coeff b.val).coeff i.val * y ^ i.val * x ^ b.val := by
  have he := congrArg (fun P : Polynomial k[X] => (P.eval (C x)).eval y) e
  simp only [bi,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,eval_add] at he
  rw [eval_width (n:=n-4) Q (C x) (fun b hb => source_bound e cut b (by omega))] at he
  simp only [eval_finsetSum,eval_mul,eval_pow,eval_C] at he
  refine Eq.trans ?_ (he.trans ?_)
  · exact sum_congr rfl fun i _ => sum_congr rfl fun b _ => by ring
  · apply congrArg ((x+y)*·)
    apply sum_congr rfl
    intro b _
    rw [eval_width (n:=n-j) _ y (target_bound e b.val),sum_mul]

#print axioms expand
end
end Harborth.Even47.Limits
