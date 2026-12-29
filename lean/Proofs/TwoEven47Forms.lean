import Even47Variance
import ThreeOdd47Specialize

namespace Harborth.TwoEven47.TraceSystem
open Even47 Finset Matrix Harborth.EvenStage.Positive.Filtration
noncomputable section
variable {k n t : ℕ} {Z : Type} [Field Z] [Algebra F Z] [CharP Z 2]

abbrev Left (k t : ℕ) := Fin k × Fin t
abbrev Right (k n t : ℕ) := Fin k × Fin (n-t)
abbrev Coord (k n t : ℕ) := Left k t ⊕ Right k n t
variable (B : BipTable k (Fin n)) (l : A k → Z) (y : Fin n → Z) (b : Fin n)

def coeff (r : A k) (i : Right k n t) (j : Left k t) : Z :=
  ∑ c, ∑ s, weight y c * y c ^ i.2.val * weight l s * l s ^ i.1.val *
    algebraMap F Z (B.R (r,b) (s,c)) * (l s ^ j.1.val * y c ^ j.2.val)

def residual (r : A k) (i : Right k n t) : Coord k n t → Z :=
  Sum.elim (coeff B l y b r i) (fun j => if j = i then 1 else 0)

def P (t : ℕ) (r : A k) : Matrix (Fin t ⊕ Right k n t) (Coord k n t) Z :=
  Matrix.of (Sum.elim (fun h => Sum.elim (fun j => if j.2 = h then l r ^ j.1.val else 0)
    (fun _ => 0)) (residual B l y b r))

def Q (t : ℕ) (r : A k) : Matrix (Right k n t) (Coord k n t) Z :=
  Matrix.of fun i j => residual B l y b r i j +
    l r ^ i.1.val * residual B l y b r (⟨0,by have h := i.1.isLt; omega⟩,i.2) j

def Pspace (x : A k → Z) (t : ℕ) :=
  space x (fun r => LinearMap.ker (P B l y b t r).mulVecLin) (k-1)
def Qspace (x : A k → Z) (t : ℕ) :=
  space x (fun r => LinearMap.ker (Q B l y b t r).mulVecLin) (k-1)

def diff (r : A k) (v : Coord k n t → Z) (i : Right k n t) :=
  (∑ j, coeff B l y b r i j * v (.inl j)) + v (.inr i)

omit [CharP Z 2] in
theorem dot_residual (r : A k) (v : Coord k n t → Z) (i : Right k n t) :
    (residual B l y b r i) ⬝ᵥ v = diff B l y b r v i := by
  simp only [dotProduct,residual,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,if_true,diff]

omit [CharP Z 2] in
theorem mem_P (r : A k) (v : Coord k n t → Z) :
    v ∈ LinearMap.ker (P B l y b t r).mulVecLin ↔
      (∀ m : Fin t, ∑ h : Fin k, l r ^ h.val * v (.inl (h,m)) = 0) ∧
      ∀ i, diff B l y b r v i = 0 := by
  rw [LinearMap.mem_ker,mulVecLin_apply,funext_iff,Sum.forall]
  simp only [mulVec,P,of_apply,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,dot_residual]
  simp only [dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,Sum.elim_inl,Sum.elim_inr,
    ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true,sum_const_zero,add_zero]

theorem mem_Q (r : A k) (v : Coord k n t → Z) :
    v ∈ LinearMap.ker (Q B l y b t r).mulVecLin ↔
      ∀ i, diff B l y b r v i = l r ^ i.1.val * diff B l y b r v (⟨0,by have h := i.1.isLt; omega⟩,i.2) := by
  rw [LinearMap.mem_ker,mulVecLin_apply,funext_iff]
  apply forall_congr'
  intro i
  conv_rhs => rw [← CharTwo.add_eq_zero]
  simp only [mulVec,Q,of_apply,Pi.zero_apply,← dot_residual,dotProduct,add_mul,
    sum_add_distrib,mul_sum,mul_assoc]

#print axioms mem_P
#print axioms mem_Q
end
end Harborth.TwoEven47.TraceSystem
