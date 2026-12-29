import Even47Factor
namespace Harborth.Even47.Limits
open Polynomial Finset
noncomputable section
variable {k : Type} [Field k] {n j : ℕ}
variable (f : Fin (n-j) → Fin n → k)

theorem bi_coeff (b h : ℕ) :
    ((bi f).coeff b).coeff h =
      ∑ i, ∑ t, if i.val = h ∧ t.val = b then f i t else 0 := by
  simp only [bi,finsetSum_coeff,coeff_C_mul,coeff_X_pow,mul_ite,mul_one,mul_zero]
  refine sum_congr rfl fun i _ => sum_congr rfl fun t _ => ?_
  by_cases e : t.val = b
  · subst b
    by_cases u : i.val = h
    · subst h; simp
    · simp [u,Ne.symm u]
  · simp [e,Ne.symm e]

theorem bi_injective {g : Fin (n-j) → Fin n → k} (h : bi f = bi g) : f = g := by
  funext i b
  have e := congrArg (fun P : Polynomial k[X] => (P.coeff b.val).coeff i.val) h
  simpa [bi_coeff,Fin.ext_iff.symm,ite_and] using e

variable {f} {Q : Polynomial k[X]}

theorem target_bound (e : bi f = (X+C X)*Q) (b h : ℕ) (hh : n-j ≤ h) :
    (Q.coeff b).coeff h = 0 := by
  induction b generalizing h with
  | zero =>
    have z := bi_coeff f 0 (h+1)
    rw [e,add_mul,coeff_add,coeff_X_mul_zero,zero_add,coeff_C_mul,coeff_X_mul] at z
    exact z.trans (sum_eq_zero fun i _ => sum_eq_zero fun t _ => if_neg (by omega))
  | succ b ih =>
    have z := bi_coeff f (b+1) (h+1)
    rw [e,add_mul,coeff_add,coeff_X_mul,coeff_C_mul,coeff_add,coeff_X_mul,
      ih (h+1) (by omega),zero_add] at z
    exact z.trans (sum_eq_zero fun i _ => sum_eq_zero fun t _ => if_neg (by omega))

theorem source_bound (e : bi f = (X+C X)*Q)
    (cut : ∀ i (t : Fin n), n ≤ t.val+3 → f i t = 0) (b : ℕ) (hb : n ≤ b+4) :
    Q.coeff b = 0 := by
  by_cases z : Q = 0
  · simp [z]
  have h : (bi f).degree < ↑(n-3) := by
    rw [← mem_degreeLT]
    unfold bi
    apply Submodule.sum_mem
    intro i _
    apply Submodule.sum_mem
    intro t _
    by_cases ht : n ≤ t.val+3
    · simp [cut i t ht]
    rw [mem_degreeLT,degree_mul,degree_X_pow]
    apply lt_of_le_of_lt (add_le_add_left (degree_C_le : (C (C (f i t)*X^i.val)).degree ≤ 0) _)
    rw [zero_add]
    exact_mod_cast (show t.val < n-3 by omega)
  rw [e,degree_mul,degree_X_add_C,degree_eq_natDegree z] at h
  have t : 1 + Q.natDegree < n-3 := by exact_mod_cast h
  exact coeff_eq_zero_of_natDegree_lt (by omega)

#print axioms source_bound
#print axioms target_bound
end
end Harborth.Even47.Limits
