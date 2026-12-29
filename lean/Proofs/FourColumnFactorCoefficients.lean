import SpokeNoPoleSample
namespace Harborth.BasePaper.Spoke.Four
open Harborth.ParallelSmallOdd Harborth.BasePaper.Spoke.NoPole
noncomputable section
variable {K : Type} [Field K] {a : ℕ}

def high (V : NoPole.Tensor K a 3) : Fin 4 → Box K a :=
  ![V 0 0, V 0 1 + V 1 0, V 0 2 + V 1 1 + V 2 0, V 0 3 + V 1 2 + V 2 1 + V 3 0]

def quotient (V : NoPole.Tensor K a 3) : NoPole.Tensor K a 2 :=
  ![![V 1 0, -V 0 2, -V 0 3], ![V 2 0, V 2 1 + V 3 0, 0], ![V 3 0, 0, 0]]

lemma expand (V : NoPole.Tensor K a 3) (total : ∀ i j, 3 < i.val+j.val → V i j = 0)
    (x z : K) :
    sample V x z = V 0 0 + z • V 0 1 + z^2 • V 0 2 + z^3 • V 0 3 +
      x • V 1 0 + (x*z) • V 1 1 + (x*z^2) • V 1 2 +
      x^2 • V 2 0 + (x^2*z) • V 2 1 + x^3 • V 3 0 := by
  have v13 := total 1 3 (by decide)
  have v22 := total 2 2 (by decide)
  have v23 := total 2 3 (by decide)
  have v31 := total 3 1 (by decide)
  have v32 := total 3 2 (by decide)
  have v33 := total 3 3 (by decide)
  unfold sample
  rw [Fin.sum_univ_four]
  rw [Fin.sum_univ_four,Fin.sum_univ_four,Fin.sum_univ_four,Fin.sum_univ_four]
  norm_num [v13,v22,v23,v31,v32,v33]
  abel

lemma diagonal (V : NoPole.Tensor K a 3) (total : ∀ i j, 3 < i.val+j.val → V i j = 0)
    (x : K) : series (high V) x = sample V x x := by
  rw [expand V total]
  unfold series
  rw [Fin.sum_univ_four]
  rw [show high V 0 = V 0 0 from rfl,show high V 1 = V 0 1 + V 1 0 from rfl,
    show high V 2 = V 0 2 + V 1 1 + V 2 0 from rfl,
    show high V 3 = V 0 3 + V 1 2 + V 2 1 + V 3 0 from rfl]
  norm_num
  module

lemma divide (V : NoPole.Tensor K a 3) (total : ∀ i j, 3 < i.val+j.val → V i j = 0)
    (z : ∀ i, high V i = 0) (x y : K) : sample V x y = (x-y) • sample (quotient V) x y := by
  have e₀ : V 0 0 = 0 := z 0
  have e₁ : V 0 1 = - V 1 0 := eq_neg_of_add_eq_zero_left (z 1)
  have e₂ : V 1 1 = - V 0 2 - V 2 0 := by
    have t : V 0 2 + V 1 1 + V 2 0 = 0 := z 2
    apply sub_eq_zero.mp
    convert t using 1
    abel
  have e₃ : V 1 2 = -V 0 3 - V 2 1 - V 3 0 := by
    have t : V 0 3 + V 1 2 + V 2 1 + V 3 0 = 0 := z 3
    apply sub_eq_zero.mp
    convert t using 1
    abel
  rw [expand V total,e₀,e₁,e₂,e₃]
  unfold sample
  rw [Fin.sum_univ_three]
  rw [Fin.sum_univ_three,Fin.sum_univ_three,Fin.sum_univ_three]
  rw [show quotient V 0 0 = V 1 0 from rfl,
    show quotient V 0 1 = -V 0 2 from rfl,
    show quotient V 0 2 = -V 0 3 from rfl,
    show quotient V 1 0 = V 2 0 from rfl,
    show quotient V 1 1 = V 2 1 + V 3 0 from rfl,
    show quotient V 1 2 = 0 from rfl,
    show quotient V 2 0 = V 3 0 from rfl,
    show quotient V 2 1 = 0 from rfl,
    show quotient V 2 2 = 0 from rfl]
  norm_num
  module

#print axioms divide
end
end Harborth.BasePaper.Spoke.Four
