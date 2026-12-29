import SpokeTensorPoly
import PencilInterpolation

/-! Recover the original pole-free coefficients. Restrict first to all
lines y=x*w, then isolate the homogeneous degree and the power of 1+w. -/
namespace Harborth.BasePaper.Spoke.NoPole
open Polynomial Finset
noncomputable section
variable {a d h : ℕ} {K : Type} [Field K]

lemma pol_line (p : Index a d h) (x w : K) :
    pol p x (x*w) = w^(p.j-d) * (1+w)^(p.k-h) * x^p.j := by
  have e : min p.j d - (p.k-h) + (p.j-d) + (p.k-h) = p.j := by have := p.hk; omega
  rw [pol,show x+x*w=x*(1+w) by ring,mul_pow,mul_pow]
  calc
    _ = w^(p.j-d) * (1+w)^(p.k-h) * (x^(min p.j d - (p.k-h)) * x^(p.j-d) * x^(p.k-h)) := by ring
    _ = _ := by rw [← pow_add,← pow_add,e]

variable [Infinite K]

theorem pol_independent (f : Index a d h → K)
    (supported : ∀ p, f p ≠ 0 → h ≤ p.k)
    (zero : ∀ x y : K, ∑ p, f p * pol p x y = 0) : f = 0 := by
  have line (w : K) :
      Pencil.series (fun p => f p * (w^(p.j-d) * (1+w)^(p.k-h))) Index.j = 0 := by
    apply Polynomial.funext
    intro x
    rw [Pencil.series_eval,eval_zero]
    simpa only [pol_line,mul_assoc] using zero x (x*w)
  funext p
  by_cases nz : f p ≠ 0
  · have h0 : Pencil.series (fun q => if q.j=p.j then f q else 0) (fun q => q.k-h) = 0 := by
      apply eq_of_infinite_eval_eq _ _ ((Set.finite_singleton (1:K)).infinite_compl.mono ?_)
      intro z hz
      change z ≠ 1 at hz
      change Polynomial.eval z _ = Polynomial.eval z 0
      rw [Pencil.series_eval,eval_zero]
      apply mul_left_cancel₀ (pow_ne_zero (p.j-d) (sub_ne_zero.mpr hz))
      rw [mul_zero,mul_sum]
      have e := congrArg (fun P : K[X] => P.coeff p.j) (line (z-1))
      simp only [Pencil.series_coeff,coeff_zero,add_sub_cancel] at e
      refine Eq.trans ?_ e
      refine sum_congr rfl fun q _ => ?_
      split
      · next eq => rw [eq]; ring
      · ring
    have hv := congrArg (fun P : K[X] => P.coeff (p.k-h)) h0
    simp only [Pencil.series_coeff,coeff_zero] at hv
    rw [sum_eq_single_of_mem p (mem_univ p)] at hv
    · simp [nz] at hv
    · intro q _ ne
      split_ifs with ek ej
      · by_contra nq
        have := supported p nz
        have := supported q nq
        exact ne (Index.ext ej (by omega))
      all_goals rfl
  · exact not_ne_iff.mp nz


theorem tensor_independent (A : Index a d h → Index a d h → K)
    (supported : ∀ p q, A p q ≠ 0 → h ≤ p.k ∧ h ≤ q.k)
    (zero : ∀ x y u v : K, ∑ p, ∑ q, A p q * pol p x y * pol q u v = 0) : A = 0 := by
  have right (u v : K) : (fun p => ∑ q, A p q * pol q u v) = 0 := by
    refine pol_independent _ ?_ ?_
    · intro p nz
      by_contra bad
      apply nz
      refine sum_eq_zero fun q _ => ?_
      have : A p q = 0 := by by_contra ne; exact bad (supported p q ne).1
      rw [this,zero_mul]
    · intro x y
      refine Eq.trans ?_ (zero x y u v)
      refine sum_congr rfl fun p _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun _ _ => by ring
  funext p
  exact pol_independent (A p) (fun q ne => (supported p q ne).2)
    (fun u v => congrFun (right u v) p)

#print axioms tensor_independent
end
end Harborth.BasePaper.Spoke.NoPole
