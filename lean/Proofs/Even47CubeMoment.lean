import Even47Cube
namespace Harborth.Even47.Cube
open Finset Polynomial
noncomputable section
variable {a d j : ℕ} {D : B1 a d} {f : Coef a d j}
set_option maxHeartbeats 1000000

def value (f : Coef a d j) (r : A a) (q : A d) (z : K a d) : K a d :=
  ∑ i : Box a d j, f i * s r ^ i.1.val * u q ^ i.2.1.val * z ^ i.2.2.val

def mask (D : B1 a d) (f : Coef a d j) (h : Test a d j) (t : T a d) : K a d :=
  ∑ r : A a, ∑ q : A d,
    weight (s (d:=d)) r * weight (u (a:=a)) q *
    algebraMap F (K a d) (D.R (.inl (r,q)) (.inr t)) *
    s r ^ h.1.val * u q ^ h.2.val * value f r q (lam t)

private theorem expand_mask (D : B1 a d) (f : Coef a d j) (h : Test a d j) (b : ℕ) :
    ∑ t, weight lam t * lam t ^ b * mask D f h t =
    ∑ i : Box a d j, (∑ r : A a, ∑ q : A d, ∑ t : T a d,
      weight (s (d:=d)) r * weight (u (a:=a)) q * weight lam t *
      algebraMap F (K a d) (D.R (.inl (r,q)) (.inr t)) *
      s r ^ (h.1.val + i.1.val) * u q ^ (h.2.val + i.2.1.val) *
      lam t ^ (b + i.2.2.val)) * f i := by
  simp only [mask,value,mul_sum,sum_mul]
  simp_rw [sum_comm (γ := Box a d j)]
  simp_rw [sum_comm (γ := T a d) (α := A a),sum_comm (γ := T a d) (α := A d)]
  refine sum_congr rfl fun i _ => sum_congr rfl fun p _ => sum_congr rfl fun q _ =>
    sum_congr rfl fun t _ => ?_
  simp only [pow_add]; ring

theorem interpolant_iff (D : B1 a d) (f : Coef a d j)
    (hz : f ∈ LinearMap.ker (moments D j).mulVecLin) (hp : P a d ≤ a+d) :
    f ∈ LinearMap.ker (extra D j).mulVecLin ↔ ∀ h : Test a d j,
      ∃! g : (K a d)[X], g.degree < ↑(a+d-P a d) ∧ ∀ t, g.eval (lam t) = mask D f h t := by
  have hc : Fintype.card (T a d) = 2*(a+d) := by simp [T,A]; omega
  have hl : Function.Injective (lam (a:=a) (d:=d)) := node_injective.comp Sum.inr_injective
  simp_rw [← scalar_test hl _ (show a+d-P a d ≤ Fintype.card (T a d) by omega), expand_mask]
  constructor
  · intro he h b hb
    by_cases h' : b < a+d
    · exact congrFun (LinearMap.mem_ker.mp hz) (h.1,h.2,⟨b,h'⟩)
    · rw [show b = a+d+(b-(a+d)) by omega]
      exact congrFun (LinearMap.mem_ker.mp he) (h,⟨b-(a+d),by omega⟩)
  · intro h
    apply LinearMap.mem_ker.mpr
    funext i
    exact h i.1 (a+d+i.2.val) (by omega)


def poly (f : Coef a d j) (i : U a d j) : (K a d)[X] :=
  ∑ n : Fin (a+d), C (f (i.1,i.2,n)) * X^n.val

theorem poly_degree (hf : f ∈ common D j) (i : U a d j) :
    (poly f i).degree < ↑(a+d-P a d) := by
  rw [← mem_degreeLT]
  apply Submodule.sum_mem
  intro n _
  rw [mem_degreeLT]
  by_cases h : n.val < a+d-P a d
  · exact lt_of_le_of_lt (degree_C_mul_X_pow_le _ _) (by exact_mod_cast h)
  have e := congrFun (LinearMap.mem_ker.mp hf.1.2)
    (i,⟨n.val-(a+d-P a d),by omega⟩)
  change (if h : a+d-P a d+(n.val-(a+d-P a d)) < a+d then
    f (i.1,i.2,⟨_,h⟩) else 0) = 0 at e
  rw [dif_pos (by omega)] at e
  rw [show (⟨a+d-P a d+(n.val-(a+d-P a d)),by omega⟩ : Fin (a+d)) = n from
    Fin.ext (by simp; omega)] at e
  simp [e]

theorem value_poly (f : Coef a d j) (r : A a) (q : A d) (z : K a d) :
    value f r q z = ∑ i : U a d j, (poly f i).eval z * s r ^ i.1.val * u q ^ i.2.val := by
  simp only [value,poly,Box,U,Fintype.sum_prod_type,eval_finsetSum,eval_mul,eval_C,
    eval_pow,eval_X,sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

#print axioms value_poly
#print axioms poly_degree
#print axioms interpolant_iff
end
end Harborth.Even47.Cube
