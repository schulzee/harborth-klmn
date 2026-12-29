import TwoEven47Eval

namespace Harborth.TwoEven47
open Even47 Even47.Cube Finset Module Polynomial
noncomputable section
variable {a d j : ℕ}

theorem recover {k : Type} [Field k] {ι : Type} [Fintype ι] {m : ℕ}
    {x : ι → k} (hx : Function.Injective x) (hm : m ≤ Fintype.card ι)
    (f : Fin m → k) (h : ∀ i, ∑ r, f r * x i ^ r.val = 0) : f = 0 := by
  let p := ∑ r, C (f r) * X ^ r.val
  have hp : p.degree < ↑m := by
    rw [← mem_degreeLT]
    apply Submodule.sum_mem
    intro r _
    rw [mem_degreeLT]
    exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by exact_mod_cast r.isLt)
  have z : p = 0 := by
    apply Polynomial.eq_of_degrees_lt_of_eval_index_eq univ hx.injOn
    · rw [card_univ]
      exact lt_of_lt_of_le hp (by exact_mod_cast hm)
    · simp
    intro i _
    simpa [p,eval_finsetSum] using h i
  funext i
  have k := congrArg (fun q : k[X] => q.coeff i.val) z
  simpa [p,finsetSum_coeff,coeff_C_mul,coeff_X_pow,Fin.val_inj] using k

theorem sx : Function.Injective (s (a:=a) (d:=d)) :=
  node_injective.comp (Sum.inl_injective.comp Sum.inl_injective)
theorem uy : Function.Injective (u (a:=a) (d:=d)) :=
  node_injective.comp (Sum.inl_injective.comp Sum.inr_injective)
theorem lz : Function.Injective (lam (a:=a) (d:=d)) :=
  node_injective.comp Sum.inr_injective

theorem values_inj {f : Coef a d j} (h : ∀ p q r, value f p q (lam r) = 0) :
    f = 0 := by
  have zz (p : A a) (q : A d) := recover (lz (a:=a) (d:=d)) (m:=a+d)
    (by simp [T,A]; omega)
    (fun r => ∑ i, ∑ l, f (i,l,r) * s p ^ i.val * u q ^ l.val) (by
      intro r
      rw [← h p q r]
      simp only [value,Fintype.sum_prod_type,sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm)
  have yy (p : A a) (r : Fin (a+d)) := recover (uy (a:=a) (d:=d)) (m:=d-j)
    (by simp [A]; omega) (fun l => ∑ i, f (i,l,r) * s p ^ i.val) (by
      intro q
      simp only [sum_mul]
      rw [sum_comm]
      exact congrFun (zz p q) r)
  funext z
  exact congrFun (recover (sx (a:=a) (d:=d)) (m:=a-j)
    (by simp [A]; omega) (fun i => f (i,z.2)) fun p => congrFun (yy p z.2.2) z.2.1) z.1

theorem recoverA {f : Coef a d j} (h : ∀ p q, value f p q (lam (.inl p)) = 0) :
    f ∈ LinearMap.ker (zeroA a d j).mulVecLin := by
  apply LinearMap.mem_ker.mpr
  funext x
  refine congrFun (g:=0) (f:=fun i => (zeroA a d j).mulVecLin f (x.1,i)) ?_ x.2
  apply recover (uy (a:=a) (d:=d)) (by simp [A]; omega)
  intro q
  rw [← h x.1 q]
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,zeroA,Matrix.of_apply,
    sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  unfold value
  apply sum_congr rfl
  intro i _
  rw [sum_ite_eq' _ i.2.1]
  simp only [mem_univ,if_true]
  ring

theorem recoverB {f : Coef a d j} (h : ∀ p q, value f p q (lam (.inr q)) = 0) :
    f ∈ LinearMap.ker (zeroB a d j).mulVecLin := by
  apply LinearMap.mem_ker.mpr
  funext x
  refine congrFun (g:=0) (f:=fun i => (zeroB a d j).mulVecLin f (x.1,i)) ?_ x.2
  apply recover (sx (a:=a) (d:=d)) (by simp [A]; omega)
  intro p
  rw [← h p x.1]
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,zeroB,Matrix.of_apply,
    sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  unfold value
  apply sum_congr rfl
  intro i _
  rw [sum_ite_eq' _ i.1]
  simp only [mem_univ,if_true]
  ring

#print axioms values_inj
#print axioms recoverA
#print axioms recoverB
end
end Harborth.TwoEven47
