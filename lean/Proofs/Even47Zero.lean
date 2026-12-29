import Even47Lift
namespace Harborth.Even47.Limits
open Harborth.EvenStage.OrderOne.Shift LinearMap Finset
noncomputable section
variable {a d j : ℕ} {D : B1 a d} {f : Box a d j → Fr (K a d)}

def zeroShift (t : T a d) :=
  algebraMap (K a d) (Fr (K a d)) (node (.inl t)) +
    inc Polynomial.X * algebraMap (K a d) (Fr (K a d)) (lam t)

theorem row_zero (hf : f ∈ ker ((allRows D j).map (Even47.extend a d)).mulVecLin)
    (r : A a) (m : Fin (d-j)) :
    ∑ h : Fin (a-j), ∑ b : Fin (a+d),
      algebraMap (K a d) (Fr (K a d)) (s r) ^ h.val *
      (inc Polynomial.X * zeroShift (.inl r)) ^ b.val * f (h,m,b) = 0 := by
  simp only [allRows,stack_map,Submodule.mem_inf] at hf
  have e := congrFun (mem_ker.mp hf.1.1.1.1) (r,m)
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    Matrix.map_apply,zeroA,Matrix.of_apply,apply_ite (Even47.extend a d),
    map_zero,map_mul,map_pow,ite_mul,zero_mul,Pi.zero_apply,
    s,lam,extend_node] at e
  simp_rw [sum_comm (s:= (univ : Finset (Fin (d-j)))) (t:=(univ : Finset (Fin (a+d))))] at e
  simp at e
  exact e

theorem col_zero (hf : f ∈ ker ((allRows D j).map (Even47.extend a d)).mulVecLin)
    (q : A d) (h : Fin (a-j)) :
    ∑ m : Fin (d-j), ∑ b : Fin (a+d),
      algebraMap (K a d) (Fr (K a d)) (u q) ^ m.val *
      (zeroShift (.inr q))⁻¹ ^ b.val * f (h,m,b) = 0 := by
  simp only [allRows,stack_map,Submodule.mem_inf] at hf
  have e := congrFun (mem_ker.mp hf.1.1.1.2) (q,h)
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
    Matrix.map_apply,zeroB,Matrix.of_apply,apply_ite (Even47.extend a d),
    map_zero,map_mul,map_pow,ite_mul,zero_mul,Pi.zero_apply,
    u,lam,extend_node] at e
  rw [sum_comm] at e
  simp_rw [sum_comm (s:= (univ : Finset (Fin (a-j)))) (t:=(univ : Finset (Fin (a+d))))] at e
  simp at e
  exact e

#print axioms row_zero
#print axioms col_zero
end
end Harborth.Even47.Limits
