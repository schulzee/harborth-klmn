import Even47LeadingValue
namespace Harborth.Even47.Limits
open Harborth.EvenStage.OrderOne.Shift Finset Harborth.Even47.Cube LinearMap
noncomputable section
variable {a d j : ℕ} {D : B1 a d} {f : LiftCoef a d j} {v : EvalCoef a d j}
set_option maxHeartbeats 1400000

def fixed (D : B1 a d) (h : Test a d j) (t : T a d) (r : A a) (q : A d) : K a d :=
  weight (s (d:=d)) r * weight (u (a:=a)) q *
    algebraMap F (K a d) (D.R (.inl (r,q)) (.inr t)) * s r ^ h.1.val * u q ^ h.2.val

def raw (f : LiftCoef a d j) (e : ℕ) (t : T a d) (r : A a) (q : A d) :=
  Even47.extend a d (weight lam t) * Even47.extend a d (lam t) ^ e * before f t r q

theorem ext_s (r : A a) : Even47.extend a d (s r) = algebraMap (K a d) (Fr (K a d)) (s r) :=
  extend_node _

theorem ext_u (q : A d) : Even47.extend a d (u q) = algebraMap (K a d) (Fr (K a d)) (u q) :=
  extend_node _

theorem ext_F (a d : ℕ) (x : F) :
    Even47.extend a d (algebraMap F (K a d) x) =
      algebraMap (K a d) (Fr (K a d)) (algebraMap F (K a d) x) := by
  have h : x = 0 ∨ x = 1 := by revert x; decide
  rcases h with rfl|rfl <;> simp

theorem moment_expansion (hf : f ∈ ker ((allRows D j).map (Even47.extend a d)).mulVecLin)
    (h : Test a d j) (e : Fin (a+d)) :
    ∑ t, ∑ r, ∑ q, algebraMap (K a d) (Fr (K a d)) (fixed D h t r q) *
      raw f e.val t r q = 0 := by
  simp only [allRows,stack_map,Submodule.mem_inf] at hf
  have he := congrFun (mem_ker.mp hf.1.1.2) (h.1,h.2,e)
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Matrix.map_apply,moments,
    Matrix.of_apply,map_sum,map_mul,map_pow,ext_s,ext_u,ext_F,Pi.zero_apply,sum_mul] at he
  simp_rw [sum_comm (γ := Box a d j) (α := A a),sum_comm (γ := Box a d j) (α := A d),
    sum_comm (γ := Box a d j) (α := T a d)] at he
  rw [sum_comm]
  simp_rw [sum_comm (γ := T a d) (α := A d)]
  refine Eq.trans ?_ he
  apply sum_congr rfl; intro r _
  apply sum_congr rfl; intro q _
  apply sum_congr rfl; intro t _
  simp only [raw,before,Box,U,Fintype.sum_prod_type,mul_sum,fixed,weight,
    map_mul,map_pow,map_prod,map_inv₀,map_add,ext_s,ext_u,pow_add]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro m _
  apply sum_congr rfl; intro b _
  ring

theorem scaled (hf : f ∈ ker ((allRows D j).map (Even47.extend a d)).mulVecLin)
    (h : Test a d j) (e : Fin (a+d)) (n : ℕ) (x : T a d → A a → A d → K a d)
    (hx : ∀ t r q, Red (eps (K a d)^n * raw f e.val t r q) (uProd a d * x t r q)) :
    ∑ t, ∑ r, ∑ q, fixed D h t r q * x t r q = 0 := by
  apply (mul_eq_zero.mp (show uProd a d * (∑ t, ∑ r, ∑ q, fixed D h t r q * x t r q) = 0
    from ?_)).resolve_left uProd_ne
  have hz := congrArg (fun z => eps (K a d)^n * z) (moment_expansion hf h e)
  simp only [mul_sum,mul_zero] at hz ⊢
  refine Red.eq_zero ?_ hz
  apply Red.sum; intro t _
  apply Red.sum; intro r _
  apply Red.sum; intro q _
  rw [mul_left_comm, mul_left_comm (uProd a d)]
  exact (Red.const _).mul (hx t r q)

#print axioms scaled
end
end Harborth.Even47.Limits
