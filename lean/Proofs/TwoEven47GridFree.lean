import TwoEven47GridHalf
namespace Harborth.TwoEven47.Grid
open Even47 Even47.Ordered Even47.Path Finset
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J L : Slot a d}

set_option maxHeartbeats 500000

theorem free_column (h : J ∈ spanOf (support a d)) (i : A d) :
    moment i 1 0 (J * rev J) = 0 := by
  suffices moment i 1 0 (1 * J * rev J) = 0 by simpa only [one_mul] using this
  refine test 1 (moment i 1 0) ?_ h h
  intro e he f hf
  have hz := double_power (s_injective (a:=a) (d:=d)) (s_injective (a:=a) (d:=d))
    (b:=e.s+f.y+1) (c:=e.y+f.s) (by rw [Fintype.card_fin]; unfold support at he hf; omega)
  rw [moment_eval,← mul_zero (u (a:=a) i ^ e.u * u (a:=a) i ^ e.v * u (a:=a) i ^ f.u * u (a:=a) i ^ f.v),← hz]
  simp only [sum_mul]
  simp only [one_mul,mul_sum,mono,Pi.mul_apply,rev,pow_add,pow_one,pow_zero]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem off_column (h : J ∈ spanOf (support a d)) (i : A d) :
    (∑ p, ∑ r ∈ univ.erase p, weight s p * weight s r *
      (s p * (J i p i r * J i r i p))) =
    ∑ p, weight s p ^ 2 * s p * J i p i p ^ 2 := by
  have z := free_column h i
  rw [moment_eval] at z
  conv at z =>
    lhs; arg 2; ext r
    rw [← sum_erase_add _ _ (mem_univ r)]
  rw [sum_add_distrib,CharTwo.add_eq_zero] at z
  refine Eq.trans ?_ (z.trans ?_)
  · exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by
      simp only [Pi.mul_apply,rev]; ring
  · exact sum_congr rfl fun _ _ => by simp only [Pi.mul_apply,rev]; ring

#print axioms off_column
end
end Harborth.TwoEven47.Grid
