import EvenScalarSolution
namespace Harborth.EvenScalar.Grid
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage Module
noncomputable section
variable {K : Type} [Field K] {a d : ℕ}
variable (D : Data K (2*a) (2*d)) (r : Fin (2*a)) (t : Fin (2*d))

theorem poly_add (a d : ℕ) (J L : EvenScalar.Coeff K) :
    poly a d (J + L) = poly a d J + poly a d L := by
  funext u x v y
  simp only [expand_poly,entry,Pi.add_apply,add_mul,Finset.sum_add_distrib]

theorem poly_smul (a d : ℕ) (J : EvenScalar.Coeff K) (c : K) :
    poly a d (c • J) = c • poly a d J := by
  funext u x v y
  simp only [expand_poly,entry,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_assoc]

theorem test_add (W V : Func K) :
    OrderOne.Ftest D r t (W + V) = OrderOne.Ftest D r t W + OrderOne.Ftest D r t V := by
  funext f g e h
  simp only [OrderOne.Ftest,OrderOne.tests,OrderOne.lifted,rawF,Pi.add_apply,
    mul_add,Finset.sum_add_distrib]

theorem test_smul (W : Func K) (c : K) :
    OrderOne.Ftest D r t (c • W) = c • OrderOne.Ftest D r t W := by
  funext f g e h
  simp only [OrderOne.Ftest,OrderOne.tests,OrderOne.lifted,rawF,Pi.smul_apply,
    smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

def space : Submodule K (EvenScalar.Coeff K) where
  carrier := { J | Solution D r t J }
  zero_mem' := by
    refine ⟨by simp [Supported],by simp [Exchange],?_,?_⟩
    · simp [OrderOne.Crossed,poly,part,term]
    simp [AllTiers,OrderOne.Ftest,OrderOne.tests,rawF,OrderOne.lifted,poly,part,term]
  add_mem' := by
    intro J L h g
    change Solution D r t J at h
    change Solution D r t L at g
    refine ⟨?_,⟨?_,?_⟩,?_,?_⟩
    · intro f e u y nz
      by_cases w : J f e u y = 0
      · exact g.support _ _ _ _ (by simpa [w] using nz)
      exact h.support _ _ _ _ w
    · intro f e u y; simp only [Pi.add_apply]; rw [h.alternating.1,g.alternating.1]
    · intro f e; simp [h.alternating.2,g.alternating.2]
    · intro p i q j ne neq z
      rw [poly_add]; simp only [Pi.add_apply,h.crossing _ _ _ _ ne neq z,
        g.crossing _ _ _ _ ne neq z,add_zero]
    rw [poly_add,test_add]
    intro c hc f hf m hm k hk l hl
    simp only [Pi.add_apply]
    rw [add_add_add_comm,h.tiers _ hc _ hf _ hm _ hk _ hl,g.tiers _ hc _ hf _ hm _ hk _ hl,
      add_add_add_comm]
  smul_mem' := by
    intro c J h
    change Solution D r t J at h
    refine ⟨?_,⟨?_,?_⟩,?_,?_⟩
    · intro f e u y nz
      exact h.support _ _ _ _ (right_ne_zero_of_mul (show c * J f e u y ≠ 0 from nz))
    · intro f e u y; simp only [Pi.smul_apply]; rw [h.alternating.1]
    · intro f e; simp [h.alternating.2]
    · intro p i q j ne neq z
      rw [poly_smul]; simp [h.crossing _ _ _ _ ne neq z]
    rw [poly_smul,test_smul]
    intro c hc f hf m hm k hk l hl
    simp only [Pi.smul_apply,smul_eq_mul,← mul_add,h.tiers c hc f hf m hm k hk l hl]

end
end Harborth.EvenScalar.Grid
