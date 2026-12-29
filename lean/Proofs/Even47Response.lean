import Even47Vertical
import Even47Laurent

/-! The horizontal response is a sum over the source monomials
and the three indices of H. The weights and fixed row evaluations
are absorbed into b. -/
namespace Harborth.Even47.Compare
open Finset
noncomputable section
variable {k I : Type} [Field k] [CharP k 2]

/-- A high source degree must be included in the first power before
taking a polynomial part. The response recursion still telescopes. -/
def shiftedResponse (S : Finset I) (b : I → k) (f : I → ℕ → ℕ → k)
    (x y : I → ℕ) (m p q : ℕ) :=
  ∑ i ∈ S, b i * (part (f i) m (x i+p) (y i+q) + part (f i) m (x i+q) (y i+p))

theorem shifted_rec (S : Finset I) (b : I → k) (f : I → ℕ → ℕ → k)
    (x y : I → ℕ) (m p q : ℕ) :
    shiftedResponse S b f x y (m+1) (p+1) q + shiftedResponse S b f x y (m+1) p (q+1) =
    shiftedResponse S b f x y m p q := by
  unfold shiftedResponse
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [← Nat.add_assoc]
  rw [← mul_add,add_add_add_comm,part_rec,add_comm (part _ _ (x i+q) _),part_rec]

theorem comparison_of_response {d c j g : ℕ} (S : Finset I) (b : I → k)
    (f : I → ℕ → ℕ → k) (x y : I → ℕ) (Z : ℕ → ℕ → ℕ → k) (err : ℕ → ℕ → k)
    (cut : ∀ m q, m < j → q < d → Z m d q = shiftedResponse S b f x y m d q)
    (pos : ∀ m p q, m+1 < j → d < p → p+j+1 ≤ d+c → p+q+j+1 ≤ d+c+g →
      Z (m+1) p q + Z (m+1) (p-1) (q+1) = Z m (p-1) q)
    (base : ∀ p q, d < p → p+j+1 ≤ d+c → p+q+j+1 ≤ d+c+g →
      (Z 0 p q + Z 0 (p-1) (q+1)) +
        (shiftedResponse S b f x y 0 p q + shiftedResponse S b f x y 0 (p-1) (q+1)) =
      err (p-1) q) : Comparison d c j g Z (shiftedResponse S b f x y) err := by
  refine ⟨cut,?_,base⟩
  intro m p q hm hp h1 h2
  refine ⟨pos m p q hm hp h1 h2,?_⟩
  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ p)] using shifted_rec S b f x y m (p-1) q

#print axioms shifted_rec
#print axioms comparison_of_response
end
end Harborth.Even47.Compare
