import Even47Last
import Even47Expand

namespace Harborth.Even47.Compare
open Polynomial Finset Limits Harborth.Paper1
noncomputable section
variable {k : Type} [Field k] {d : ℕ}

theorem outer_bound {f : Fin d → Fin d → k} {Q : Polynomial k[X]}
    (e : bi (j:=0) f = (X+C X)*Q) (b : ℕ) (hb : d ≤ b+1) :
    Q.coeff b = 0 := by
  by_cases z : Q = 0
  · simp [z]
  have h : (bi (j:=0) f).degree < ↑d := by
    rw [← mem_degreeLT]
    unfold bi
    apply Submodule.sum_mem
    intro i _
    apply Submodule.sum_mem
    intro t _
    rw [mem_degreeLT,degree_mul,degree_X_pow]
    apply lt_of_le_of_lt (add_le_add_left (degree_C_le : (C (C (f i t)*X^i.val)).degree ≤ 0) _)
    rw [zero_add]
    exact_mod_cast t.isLt
  rw [e,degree_mul,degree_X_add_C,degree_eq_natDegree z] at h
  have t : 1 + Q.natDegree < d := by exact_mod_cast h
  exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem last_factor [CharP k 2] (hd : 2 ≤ d) {u : A d → k} (hu : Function.Injective u)
    (f : Fin d → Fin d → k)
    (hz : ∀ r, ∑ i, ∑ b, u r ^ i.val * u r ^ b.val * f i b = 0) :
    ∃ g : BivPoly k (d-1) (d-2), ∀ x y : k,
      (∑ i, ∑ b, x ^ i.val * y ^ b.val * f i b) = (x+y) * evalBiv g x y := by
  obtain ⟨Q,e⟩ := factor (j:=0) hu f hz
  refine ⟨fun i b => (Q.coeff b.val).coeff i.val, fun x y => ?_⟩
  have he := congrArg (fun P : Polynomial k[X] => (P.eval (C y)).eval x) e
  simp only [bi,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,eval_add] at he
  rw [eval_width (n:=d-2+1) Q (C y) (fun b hb => outer_bound e b (by omega))] at he
  simp only [eval_finsetSum,eval_mul,eval_pow,eval_C] at he
  refine Eq.trans ?_ (he.trans ?_)
  · exact sum_congr rfl fun i _ => sum_congr rfl fun b _ => by ring
  · unfold evalBiv
    rw [add_comm y x]
    conv_rhs => arg 2; rw [sum_comm]
    apply congrArg ((x+y)*·)
    apply sum_congr rfl
    intro b _
    rw [eval_width (n:=d-1+1) _ x (fun i hi => target_bound e b.val i (by omega)),sum_mul]

#print axioms last_factor
end
end Harborth.Even47.Compare
