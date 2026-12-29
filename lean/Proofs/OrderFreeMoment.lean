import OrderFreeAxis
import OrderFreeCount
namespace Harborth.OrderFree
open Harborth.Paper1 Finset Polynomial
noncomputable section
variable {K : Type} [Field K] {N M d k n : ℕ} {A : Axis N} {P : Axis M}

structure Tests (A : Axis N) (u : Fin N → K) (d : ℕ) where
  val : Fin d → Fin N → K
  full : ∀ i : Fin d, ∀ t : ℕ, t + i.val + 2 ≤ N → ∑ a, lagrangeWeight u a * u a ^ t * val i a = 0
  side : ∀ i : Fin d, ∀ t : ℕ, t < i.val → ∑ a ∈ A.side, lagrangeWeight u a * u a ^ t * val i a = 0

def tests (A : Axis N) (u : Fin N → K) (π : Mat K d) (hu : Function.Injective u)
    (tri : ∀ i j, i < j → π i j = 0)
    (o : ∀ i j : Fin d, i < j → ∑ a ∈ A.side, lagrangeWeight u a * u a ^ i.val *
      (∑ r, π j r * u a ^ r.val) = 0) : Tests A u d where
  val := fun i a => ∑ j, π i j * u a ^ j.val
  side := fun i t h => o ⟨t,by omega⟩ i h
  full := by
    intro i t h
    simp only [Finset.mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    by_cases le : j ≤ i
    · have z := sum_lagrange_eq_zero hu (by omega)
        (P := X^(t+j.val)) (by rw [natDegree_X_pow]; omega)
      simp only [eval_pow,eval_X] at z
      rw [← mul_zero (π i j), ← z,Finset.mul_sum]
      refine sum_congr rfl fun a _ => ?_
      rw [pow_add]; ring
    simp [tri i j (lt_of_not_ge le)]

variable {u : Fin N → K} {s : Fin M → K} (X : Tests A u d) (Y : Tests P s k)
def node (r : Fin d) (f : ℕ) (i : Fin N) : K :=
  lagrangeWeight u i * u i ^ f * X.val r i

def mon (r w : Fin d) (f g : ℕ) : Mat K N :=
  fun i j => node X r f i * node X w g j

theorem skipL (r w : Fin d) (f g : ℕ) (h : f+r.val+2 ≤ N) (b : Fin N → K) :
    ∑ i, ∑ j, mon X r w f g i j * b j = 0 := by
  rw [sum_comm]
  refine sum_eq_zero fun j _ => ?_
  simp only [mon,← sum_mul, node, X.full r f h, zero_mul]

theorem skipR (r w : Fin d) (f g : ℕ) (h : g+w.val+2 ≤ N) (a : Fin N → K) :
    ∑ i, ∑ j, mon X r w f g i j * a i = 0 := by
  refine sum_eq_zero fun i _ => ?_
  simp only [mon,← sum_mul, ← mul_sum, node, X.full w g h, mul_zero,zero_mul]

theorem both (r w : Fin d) (f g : ℕ) (h : f+g+r.val+w.val+3 ≤ 2*N) :
    ∑ i, ∑ j, mon X r w f g i j * 1 = 0 := by
  rcases show f+r.val+2 ≤ N ∨ g+w.val+2 ≤ N by omega with a|a
  · exact skipL X r w f g a (fun _ => 1)
  · exact skipR X r w f g a (fun _ => 1)

theorem oneSide (r w : Fin d) (f g : ℕ) (h : f+g+1 ≤ N) (lt : r < w) :
    ∑ i, ∑ j, mon X r w f g i j * A.sideBit K j = 0 := by
  by_cases h1 : f+r.val+2 ≤ N
  · exact skipL X r w f g h1 _
  have hh : ∑ j, node X w g j * A.sideBit K j = 0 := by
    simp only [Axis.sideBit,mul_ite,mul_one,mul_zero,← sum_filter]
    simpa [node] using X.side w g (by omega)
  refine sum_eq_zero fun i _ => ?_
  simp only [mon,mul_assoc,← mul_sum,hh,mul_zero]

end
end Harborth.OrderFree
