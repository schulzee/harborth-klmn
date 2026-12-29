import Even47Table

namespace Harborth.Even47.Limits
open Polynomial Finset
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {a j : ℕ}

def bi (f : Fin (a-j) → Fin a → k) : Polynomial k[X] :=
  ∑ i, ∑ b, C (C (f i b) * X ^ i.val) * X ^ b.val

theorem factor {x : A a → k} (hx : Function.Injective x)
    (f : Fin (a-j) → Fin a → k)
    (hz : ∀ r, ∑ i, ∑ b, x r ^ i.val * x r ^ b.val * f i b = 0) :
    (X + C (X : k[X])) ∣ bi f := by
  rw [← CharTwo.sub_eq_add,dvd_iff_isRoot,IsRoot.def]
  have deg : (bi f |>.eval X).degree < ↑(univ : Finset (A a)).card := by
    simp only [bi,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,card_univ,Fintype.card_fin]
    rw [← mem_degreeLT]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.sum_mem
    intro b _
    rw [mem_degreeLT]
    rw [mul_assoc,← pow_add]
    rw [degree_mul, degree_X_pow]
    apply lt_of_le_of_lt (add_le_add_left (degree_C_le : (C (f i b)).degree ≤ 0) _)
    rw [zero_add]
    exact_mod_cast (show i.val+b.val < 2*a by omega)
  apply Polynomial.eq_of_degrees_lt_of_eval_index_eq univ hx.injOn deg (by rw [degree_zero]; exact WithBot.bot_lt_coe _)
  intro r _
  simp only [bi,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,eval_zero]
  rw [← hz r]
  exact sum_congr rfl fun i _ => sum_congr rfl fun b _ => by ring

#print axioms factor
end
end Harborth.Even47.Limits
