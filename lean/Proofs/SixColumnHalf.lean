import SixColumnProducts
namespace Harborth.SixColumn
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {n a : ℕ} {W : Nodes K n} {J Q C P : Grid n K}

lemma col_equation (hn : n=2*a+1) (tour : ∀ i, Tour (slice C i i))
    (h : Span W (ProductSupport a) J) (d : ∀ r i, J r r i i = 0) (i : Fin 6) :
    detect W C (shift W J) 0 0 i = colVal W C (J + flip J) i := by
  have z := col_all_zero hn (h.transpose (T := ProductSupport a)
    (by unfold ProductSupport; intros; omega)) i
  have e : colVal W (flip C) (flip J) i + colVal W C (flip J) i = 0 := by
    rw [← z]
    simp only [colVal,value,flip,Pi.one_apply,one_mul,← Finset.sum_add_distrib,← mul_add]
    refine Finset.sum_congr rfl fun r _ => congrArg _ (Finset.sum_congr rfl fun t _ => ?_)
    by_cases ne : t = r
    · subst t; simp [d]
    have x : C t r i i + C r t i i = 1 := (tour i).2 t r ne
    rw [← add_mul,← add_mul,x,one_mul]
  have f : colVal W C (J+flip J) i = colVal W C J i + colVal W (flip C) (flip J) i := by
    rw [CharTwo.add_eq_zero.mp e]
    simp [colVal,value,mul_add,Finset.sum_add_distrib]
  rw [f]
  simp only [colVal,value,flip,detect,response,MM,M,shift,slice,pow_zero,mul_one,
    mul_add,add_mul,Finset.sum_add_distrib,Finset.mul_sum,mul_assoc]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma square_lhs (hn : n=2*a+1) (tour : ∀ i, Tour (slice C i i))
    (h : Span W (ProductSupport a) (J*Q)) (s : Sym J) (d : ∀ r i, J r r i i = 0)
    (cross : Cross C J) (half : J = Q + flip Q) :
    test W C (shift W (J*Q)) 0 1 0 0 = lhs W C J := by
  have c : Cross C (J*Q) := by
    intro r t i j ij rt neq; simp [cross _ _ _ _ ij rt neq]
  have e : J*Q + flip (J*Q) = fun r t i j => J r t i j ^ 2 := by
    funext r t i j
    simp only [Pi.add_apply,Pi.mul_apply,flip,← s r t i j,← mul_add,pow_two]
    exact congrArg (J r t i j * ·) (congrFun (congrFun (congrFun (congrFun half r) t) i) j).symm
  rw [collapse W c]
  unfold moment lhs
  apply Finset.sum_congr rfl
  intro i _
  rw [col_equation hn tour h (by intros; simp [d]),e]
  simp only [colVal,zero_add,pow_one]
  ring

lemma square_rhs (hn : n=2*a+1) (sp : Split W C P)
    (h : Span W (ProductSupport a) (J*Q)) (s : Sym J)
    (half : J = Q + flip Q) (zero : total W P (raise W (shift W (J*Q))) = 0) :
    test W C (shift W (J*Q)) 0 1 0 0 = rhs W P J := by
  rw [test_shift,step,product_split hn sp h _ _ (by decide),product_split hn sp h _ _ (by decide),
    test_flip,test_flip,← zero_add (rhs W P J),← zero]
  simp only [rhs,test,total,raise,shift,flip,Pi.mul_apply,pow_zero,pow_one,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e : Q t r j i = J r t i j + Q r t i j := by
    rw [half]; simp only [Pi.add_apply,flip,add_right_comm (Q r t i j),CharTwo.add_self_eq_zero,zero_add]
  rw [← s r t i j,e]
  ring_nf
end
end Harborth.SixColumn
