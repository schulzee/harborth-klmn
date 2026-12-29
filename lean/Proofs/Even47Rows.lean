import Even47Response
import Even47Path

/-! D9.3 evaluated on the rows of the actual binary table. The quotient
identity is needed only away from the diagonal. -/
namespace Harborth.Even47.Compare
open Finset
noncomputable section
variable {k I : Type} [Field k] [CharP k 2] [Algebra F k] {a d : ℕ}

abbrev Rows (k : Type) (a d : ℕ) := A a → A d → A d → k

def row (D : B1 a d) (u : A d → k) (r : A a) (f : A d → A d → k) :=
  ∑ b, ∑ t ∈ univ.erase b, weight u b * weight u t * Path.entry D r b r t * f b t

def Z (D : B1 a d) (s : A a → k) (u : A d → k)
    (B : ℕ → Rows k a d) (n m p q : ℕ) :=
  ∑ r, weight s r ^ 2 * s r ^ n *
    row D u r (fun b t => u b ^ p * u t ^ q * B m r b t)

def square (D : B1 a d) (s : A a → k) (u : A d → k)
    (B : ℕ → Rows k a d) (m : ℕ) :=
  ∑ r, weight s r ^ 2 * s r *
    row D u r (fun b t => u b * B m r b t ^ 2)

def quotients (u : A d → k) (B : ℕ → Rows k a d) (j : ℕ) :=
  ∀ m, m+1 < j → ∀ r b t, t ≠ b →
    (u b + u t) * B (m+1) r b t = B m r b t

omit [CharP k 2] in
theorem Z_rec (D : B1 a d) (s : A a → k) (u : A d → k)
    (B : ℕ → Rows k a d) {j : ℕ} (h : quotients u B j)
    (n m p q : ℕ) (hm : m+1 < j) :
    Z D s u B n (m+1) (p+1) q + Z D s u B n (m+1) p (q+1) =
    Z D s u B n m p q := by
  unfold Z
  rw [← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  rw [← mul_add]
  congr 1
  unfold row
  rw [← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun t ht => ?_
  dsimp only
  rw [← h m hm r b t (mem_erase.mp ht).1,pow_succ,pow_succ]
  ring

theorem vertical_rows (D : B1 a d) (s : A a → k) (u : A d → k)
    (B : ℕ → Rows k a d) (S : Finset I) (b : I → k) (f : I → ℕ → ℕ → k)
    (x y : I → ℕ) {c i j α β g : ℕ} (w : Window a d c i j α β g)
    (h : quotients u B j) (err : ℕ → ℕ → k)
    (cut : ∀ m q, m < j → q < d →
      Z D s u B (α+β) m d q = shiftedResponse S b f x y m d q)
    (base : ∀ p q, d < p → p+j+1 ≤ d+c → p+q+j+1 ≤ d+c+g →
      (Z D s u B (α+β) 0 p q + Z D s u B (α+β) 0 (p-1) (q+1)) +
      (shiftedResponse S b f x y 0 p q + shiftedResponse S b f x y 0 (p-1) (q+1)) =
      err (p-1) q) :
    (∑ l ∈ range (c-j), ((j-1+l).choose l : k) *
      (Z D s u B (α+β) (j-1) (d+c-1-j-l) (g+l) +
       shiftedResponse S b f x y (j-1) (d+c-1-j-l) (g+l))) =
    ∑ r ∈ range (c-2*j), ((2*j-1+r).choose r : k) *
      err (d+c-1-2*j-r) (g+r) := by
  apply vertical w
  refine comparison_of_response S b f x y _ err cut ?_ base
  intro m p q hm hp _ _
  simpa only [Nat.sub_add_cancel (by omega : 1 ≤ p)] using
    Z_rec D s u B h (α+β) m (p-1) q hm

#print axioms Z_rec
#print axioms vertical_rows
end
end Harborth.Even47.Compare
