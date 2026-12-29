import Even47Pair

/-! Lemma 8.3 on a finite monomial expansion, with coefficients in the
field of grid nodes and offsets. The via kernel is the sum of the two
path terms and therefore includes both free sums. -/
namespace Harborth.Even47.Path
open Finset
noncomputable section

structure Powers where
  u : ℕ
  s : ℕ
  v : ℕ
  y : ℕ

def Powers.flip (p : Powers) : Powers := ⟨p.v,p.y,p.u,p.s⟩
def short (a d e f : ℕ) := e+2 ≤ 2*a ∧ f+2 ≤ 2*d

theorem threshold {a d : ℕ} {p : Powers} (h₁ : p.u+p.v < 4*d-2)
    (h₂ : p.s+p.y < 4*a-2) (h₃ : p.u+p.y < 2*(a+d)-2)
    (h₄ : p.s+p.v < 2*(a+d)-2) :
    short a d p.s p.u ∨ short a d p.y p.v := by unfold short; omega

variable {a d : ℕ} {k I : Type} [Field k] [Algebra F k] [CharP k 2]
    {s : A a → k} {u : A d → k}

def total (s : A a → k) (u : A d → k) (M : Kernel k a d)
    (S : Finset I) (b : I → k) (p : I → Powers) : k :=
  ∑ i ∈ S, b i * pair M (mon s u (p i).s (p i).u) (mon s u (p i).y (p i).v)

theorem split_sum (D : B1 a d) (hs : Function.Injective s) (hu : Function.Injective u)
    (S : Finset I) (b : I → k) (p : I → Powers)
    (h : ∀ i ∈ S, short a d (p i).s (p i).u ∨ short a d (p i).y (p i).v) :
    total s u (entry D) S b p =
      total s u (via D) S b p + total s u (via D) S b (Powers.flip ∘ p) := by
  unfold total
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [split D _ _ ((h i hi).imp (fun e => mon_cycle hs hu e.1 e.2)
    (fun e => mon_cycle hs hu e.1 e.2)),mul_add]
  rfl

theorem target_cyclic (D : B1 a d) (hs : Function.Injective s) (hu : Function.Injective u)
    (S : Finset I) (b : I → k) (p : I → Powers)
    (h : ∀ i ∈ S, short a d (p i).y (p i).v) :
    total s u (entry D) S b p = total s u (via D) S b p := by
  rw [split_sum D hs hu S b p (fun i hi => Or.inr (h i hi))]
  apply add_eq_left.mpr
  exact sum_eq_zero fun i hi => mul_eq_zero_of_right _
    (via_zero D (mon_cycle hs hu (h i hi).1 (h i hi).2) _)

#print axioms split_sum
#print axioms target_cyclic
end
end Harborth.Even47.Path
