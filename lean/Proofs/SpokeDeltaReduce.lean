import SpokeDeltaField
namespace Harborth.BasePaper.Spoke.NoPole
open Harborth.BasePaper.Pencil Polynomial Finset
noncomputable section
variable {K : Type} [Field K] {a d l m n : ℕ}
set_option maxHeartbeats 1700000

/-- The fraction is regular at δ = 0 and its residue equals x. -/
def Red (A : Fr K) (x : K) : Prop :=
  ∃ P Q : K[X], Q.eval 0 ≠ 0 ∧ A * inc K Q = inc K P ∧ P.eval 0 = x * Q.eval 0

namespace Red
variable {A B : Fr K} {x y : K}
theorem poly (P : K[X]) : Red (inc K P) (P.eval 0) :=
  ⟨P,1,by simp,by simp,by simp⟩
theorem const (x : K) : Red (cst K x) x := by simpa only [eval_C,cst,RingHom.comp_apply] using poly (C x)
theorem zero : Red (0 : Fr K) 0 := by simpa using const (0:K)
theorem one : Red (1 : Fr K) 1 := by simpa using const (1:K)
theorem var : Red (δ K) 0 := by simpa only [eval_X] using poly (X:K[X])

theorem at_zero (h : Red A x) (e : A = 0) : x = 0 := by
  obtain ⟨P,Q,hQ,u,v⟩ := h
  rw [e,zero_mul,eq_comm,map_eq_zero_iff _ inc_inj] at u
  rw [u,Polynomial.eval_zero,eq_comm] at v
  exact (mul_eq_zero.mp v).resolve_right hQ

theorem mul (a : Red A x) (b : Red B y) : Red (A*B) (x*y) := by
  obtain ⟨P,Q,hQ,u,v⟩ := a
  obtain ⟨R,S,hS,w,z⟩ := b
  refine ⟨P*R,Q*S,by rw [eval_mul]; exact mul_ne_zero hQ hS,?_,?_⟩
  · rw [map_mul,map_mul,← u,← w]; ring
  · rw [eval_mul,v,z,eval_mul]; ring

theorem add (a : Red A x) (b : Red B y) : Red (A+B) (x+y) := by
  obtain ⟨P,Q,hQ,u,v⟩ := a
  obtain ⟨R,S,hS,w,z⟩ := b
  refine ⟨P*S+R*Q,Q*S,by rw [eval_mul]; exact mul_ne_zero hQ hS,?_,?_⟩
  · rw [map_mul,map_add,map_mul,map_mul,← u,← w]; ring
  · rw [eval_add,eval_mul,eval_mul,v,z,eval_mul]; ring

theorem inv (a : Red A x) (ne : x ≠ 0) : Red A⁻¹ x⁻¹ := by
  have nz : A ≠ 0 := fun e => ne (a.at_zero e)
  obtain ⟨P,Q,hQ,u,v⟩ := a
  refine ⟨Q,P,by rw [v]; exact mul_ne_zero ne hQ,?_,?_⟩
  · rw [← u,inv_mul_cancel_left₀ nz]
  · rw [v,inv_mul_cancel_left₀ ne]

theorem div (a : Red A x) (b : Red B y) (ne : y ≠ 0) : Red (A/B) (x/y) := by
  rw [div_eq_mul_inv,div_eq_mul_inv]; exact a.mul (b.inv ne)

theorem pow (a : Red A x) (n : ℕ) : Red (A^n) (x^n) := by
  induction n with
  | zero => simpa using (one (K:=K))
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul a

theorem sum {ι : Type} {S : Finset ι} {f : ι → Fr K} {g : ι → K}
    (h : ∀ i, Red (f i) (g i)) : Red (∑ i ∈ S, f i) (∑ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (zero (K:=K))
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi]; exact (h i).add ih

theorem prod {ι : Type} {S : Finset ι} {f : ι → Fr K} {g : ι → K}
    (h : ∀ i ∈ S, Red (f i) (g i)) : Red (∏ i ∈ S, f i) (∏ i ∈ S, g i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (one (K:=K))
  | insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (h i (mem_insert_self _ _)).mul (ih (fun j hj => h j (mem_insert_of_mem hj)))
end Red
end
end Harborth.BasePaper.Spoke.NoPole
