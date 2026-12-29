import TwoEven47Hub
namespace Harborth.TwoEven47
open Even47 Even47.Cube Finset Matrix
noncomputable section
variable {a d j : ℕ} {f : Coef a d j}

theorem vanA (h : f ∈ LinearMap.ker (zeroA a d j).mulVecLin) (p : A a) (q : A d) :
    value f p q (lam (.inl p)) = 0 := by
  let Z := (zeroA a d j).mulVecLin f
  have hZ : Z = 0 := h
  have e : value f p q (lam (.inl p)) =
      ∑ r : Fin (d-j), (u q) ^ r.val * Z (p,r) := by
    simp only [Z,mulVecLin_apply,mulVec,dotProduct,zeroA,of_apply,mul_sum,ite_mul,mul_ite,
      zero_mul,mul_zero]
    rw [sum_comm]
    unfold value
    apply sum_congr rfl
    intro i _
    rw [sum_ite_eq' _ i.2.1]
    simp only [mem_univ,if_true]
    ring
  simp [e,hZ]

theorem vanB (h : f ∈ LinearMap.ker (zeroB a d j).mulVecLin) (p : A a) (q : A d) :
    value f p q (lam (.inr q)) = 0 := by
  let Z := (zeroB a d j).mulVecLin f
  have hZ : Z = 0 := h
  have e : value f p q (lam (.inr q)) =
      ∑ r : Fin (a-j), (s p) ^ r.val * Z (q,r) := by
    simp only [Z,mulVecLin_apply,mulVec,dotProduct,zeroB,of_apply,mul_sum,ite_mul,mul_ite,
      zero_mul,mul_zero]
    rw [sum_comm]
    unfold value
    apply sum_congr rfl
    intro i _
    rw [sum_ite_eq' _ i.1]
    simp only [mem_univ,if_true]
    ring
  simp [e,hZ]

def term (G : B1 a d) (f : Coef a d j) (p : A a) (q : A d) (r : T a d) :=
  weight (s (d:=d)) p * weight (u (a:=a)) q * weight lam r *
  algebraMap F (K a d) (G.R (.inl (p,q)) (.inr r)) * value f p q (lam r)

theorem eval_moments (G : B1 a d) (f : Coef a d j) (h : Tests a d j) :
    (moments G j).mulVecLin f h =
    ∑ p : A a, ∑ q : A d, ∑ r : T a d,
      term G f p q r * s p ^ h.1.val * u q ^ h.2.1.val * lam r ^ h.2.2.val := by
  simp only [mulVecLin_apply,mulVec,dotProduct,moments,of_apply,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_comm]
  apply sum_congr rfl
  intro q _
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  simp only [term,value,mul_sum,sum_mul,pow_add]
  apply sum_congr rfl
  intro i _
  ring

#print axioms vanA
#print axioms vanB
#print axioms eval_moments
end
end Harborth.TwoEven47
