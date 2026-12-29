import EvenTranslateDefs
namespace Harborth.EvenStage.OrderOne.Shift
open Polynomial
open scoped nonZeroDivisors
noncomputable section
variable {K : Type} [Field K] {m n : ℕ}

lemma switch_val {R : Type} [CommRing R] (A : Array4 R m n) (x y z w : R) :
    val (switch A) z w x y = val A x y z w := by
  let f (ij : I m × I m) (kl : I n × I n) :=
    A ij.1 ij.2 kl.1 kl.2 * x^ij.1.val * y^ij.2.val * z^kl.1.val * w^kl.2.val
  have eq := Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=f)
  simp only [f,Fintype.sum_prod_type] at eq
  unfold val switch
  rw [eq]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def bin (K : Type) [Field K] (i f : ℕ) : K[X] :=
  (((X : K[X][X])+C X)^i).coeff f

lemma bin_zero (i f : ℕ) (lt : i < f) : bin K i f = 0 :=
  coeff_eq_zero_of_natDegree_lt (by rw [natDegree_pow,natDegree_X_add_C,mul_one]; exact lt)

lemma bin_one (i : ℕ) : bin K i i = 1 := by
  have h := ((monic_X_add_C (X : K[X])).pow i).leadingCoeff
  simpa only [bin,leadingCoeff,natDegree_pow,natDegree_X_add_C,mul_one] using h

lemma bin_sum (i : I m) (x : K) :
    (∑ f : I m, bin K i.val f.val * (C x)^f.val) = (C x + X)^i.val := by
  rw [Fin.sum_univ_eq_sum_range (fun f => bin K i.val f * (C x)^f)]
  unfold bin
  rw [← eval_eq_sum_range' (by rw [natDegree_pow,natDegree_X_add_C,mul_one];exact i.isLt)]
  simp
end
end Harborth.EvenStage.OrderOne.Shift
