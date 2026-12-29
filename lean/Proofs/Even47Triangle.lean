import Even47Table
namespace Harborth.Even47
open Finset
variable {a d : ℕ}

def triangle (p : A a) (q : A d) : E a d → F :=
  Pi.single (.inl (p,q)) 1 + Pi.single (.inr (.inl p)) 1 + Pi.single (.inr (.inr q)) 1

theorem triangle_sum (p : A a) (q : A d) (f : E a d → F) :
    ∑ e, triangle p q e * f e =
      f (.inl (p,q)) + f (.inr (.inl p)) + f (.inr (.inr q)) := by
  simp [triangle,Pi.single_apply,add_mul,sum_add_distrib,ite_mul]

theorem triangle_cycle (p : A a) (q : A d) : boundary (triangle p q) = 0 := by
  funext v
  have h := triangle_sum p q (fun e => if v ∈ ends e then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero] at h
  rw [boundary,h,Pi.zero_apply]
  rcases v with _| (p'|q')
  · simp [ends,CharTwo.add_self_eq_zero]
  · by_cases e : p' = p <;> simp [ends,e,CharTwo.add_self_eq_zero]
  · by_cases e : q' = q <;> simp [ends,e,CharTwo.add_self_eq_zero]

def deviation (D : B1 a d) (p : A a) (q : A d) (e : E a d) : F :=
  D.R (.inl (p,q)) e + D.R (.inr (.inl p)) e + D.R (.inr (.inr q)) e

theorem path_deviation (D : B1 a d) (p r : A a) (i q : A d) :
    deviation D p i (.inl (r,q)) =
    deviation D p i (.inr (.inl r)) + deviation D p i (.inr (.inr q)) := by
  have h := D.cycles _ _ (triangle_cycle p i) (triangle_cycle r q)
  rw [sum_comm] at h
  simp_rw [mul_right_comm (triangle p i _) (triangle r q _), mul_comm _ (triangle r q _),
    ← mul_sum,triangle_sum] at h
  change deviation D p i (.inl (r,q)) + deviation D p i (.inr (.inl r)) +
    deviation D p i (.inr (.inr q)) = 0 at h
  rw [add_assoc] at h
  exact sub_eq_zero.mp (by rw [CharTwo.sub_eq_add]; exact h)

#print axioms triangle_cycle
#print axioms path_deviation
end Harborth.Even47
