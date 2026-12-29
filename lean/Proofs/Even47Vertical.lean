import Even47Convolution

/-! Propagate the two actual comparison arrays Z and T, at fixed row
exponents. The recurrence inputs are exactly the comparison identities
needed in the region reached by a single strip coefficient. -/
namespace Harborth.Even47.Compare
open Finset
variable {k : Type} [Field k] [CharP k 2]

structure Window (a d c i j α β g : ℕ) : Prop where
  pos : 1 ≤ j
  aCap : α+5+i ≤ a
  bCap : β+4+c+i ≤ a
  gCap : g+5+c ≤ d

variable {a d c i j α β g : ℕ}

theorem Window.bounds (w : Window a d c i j α β g) {p q : ℕ}
    (above : d < p) (hp : p+j+1 ≤ d+c) (sum : p+q+j+1 ≤ d+c+g) :
    p+q+3+j ≤ 2*d ∧ α+β+2+i ≤ 2*a ∧
    p+β+5+j+i ≤ a+d ∧ q+1+α+3 ≤ a+d ∧ q+1 < d ∧
    (∀ t b, a+i+b ≤ t+β → c+4+b ≤ t ∧ p ≤ d+t ∧ α+b+1 ≤ a+t) ∧
    (∀ x, d ≤ x+1+q → p+1 ≤ d+x) := by
  obtain ⟨_,_,_,_⟩ := w
  refine ⟨by omega,by omega,by omega,by omega,by omega,?_,?_⟩ <;> intros <;> omega

/-- A local error is indexed by the exponent of u and by the exponent of v. -/
structure Comparison (d c j g : ℕ) (Z T : ℕ → ℕ → ℕ → k) (err : ℕ → ℕ → k) : Prop where
  cutoff : ∀ m q, m < j → q < d → Z m d q = T m d q
  positive : ∀ m p q, m+1 < j → d < p → p+j+1 ≤ d+c → p+q+j+1 ≤ d+c+g →
    Z (m+1) p q + Z (m+1) (p-1) (q+1) = Z m (p-1) q ∧
    T (m+1) p q + T (m+1) (p-1) (q+1) = T m (p-1) q
  localError : ∀ p q, d < p → p+j+1 ≤ d+c → p+q+j+1 ≤ d+c+g →
    (Z 0 p q + Z 0 (p-1) (q+1)) + (T 0 p q + T 0 (p-1) (q+1)) = err (p-1) q

theorem vertical (w : Window a d c i j α β g)
    {Z T : ℕ → ℕ → ℕ → k} {err : ℕ → ℕ → k} (h : Comparison d c j g Z T err) :
    (∑ b ∈ range (c-j), ((j-1+b).choose b : k) *
      (Z (j-1) (d+c-1-j-b) (g+b) + T (j-1) (d+c-1-j-b) (g+b))) =
    ∑ r ∈ range (c-2*j), ((2*j-1+r).choose r : k) *
      err (d+c-1-2*j-r) (g+r) := by
  let f := fun n q => err (d+n) q
  let E := fun m n q => Z m (d+n) q + T m (d+n) q
  have hj := w.pos
  have hg := w.gCap
  apply Eq.trans _ ((vertical_coeff f c j g hj).trans _)
  · refine sum_congr rfl fun b hb => ?_
    rw [mem_range] at hb
    congr 1
    rw [show d+c-1-j-b=d+(c-1-j-b) by omega]
    apply propagation f E (j-1) (c-1-j-b) (g+b)
    · intro m q hm hq
      simp only [E,Nat.add_zero,h.cutoff m q (by omega) (by omega),CharTwo.add_self_eq_zero]
    · intro n q hn hq
      have eq := h.localError (d+(n+1)) q (by omega) (by omega) (by omega)
      rw [show d+(n+1)-1=d+n by omega, add_add_add_comm] at eq
      change E 0 (n+1) q + E 0 n (q+1) = f n q at eq
      rw [← eq,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    · intro m n q hm hn hq
      obtain ⟨z,t⟩ := h.positive m (d+(n+1)) q (by omega) (by omega) (by omega) (by omega)
      rw [show d+(n+1)-1=d+n by omega] at z t
      have eq : E (m+1) (n+1) q + E (m+1) n (q+1) = E m n q := by
        simp only [E]
        rw [add_add_add_comm,z,t]
      rw [← eq,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
  · refine sum_congr rfl fun r hr => ?_
    rw [mem_range] at hr
    simp only [f,show d+(c-1-2*j-r)=d+c-1-2*j-r by omega]

#print axioms Window.bounds
#print axioms vertical
end Harborth.Even47.Compare
