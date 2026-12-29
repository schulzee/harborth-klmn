import ThreeOdd47MixedSupport
import TwoEven47Quotient

namespace Harborth.ThreeOdd47.Mixed
open Finset
open Harborth.TwoEven47 (recover)
noncomputable section
variable {a d l m : ℕ} {Z : Type} [Field Z] (φ : K a d →+* Z)
theorem values_inj (hl : l ≤ 2*a+1) (hm : m ≤ 2*d+1) {f : Coef l m a d Z} (h : ∀ p q r, value φ f p q r = 0) :
    f = 0 := by
  have zz (p : O a) (q : O d) := recover (φ.injective.comp lin) (m:=a+d+1)
    (by simp [T,O]; omega)
    (fun r => ∑ i, ∑ l, f (i,l,r) * φ (x p) ^ i.val * φ (y q) ^ l.val) (by
      intro r
      rw [← h p q r]
      simp only [value,Fintype.sum_prod_type,sum_mul]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm)
  have yy (p : O a) (r : Fin (a+d+1)) := recover (φ.injective.comp yin) (m:=m)
    (by simp [O]; omega) (fun l => ∑ i, f (i,l,r) * φ (x p) ^ i.val) (by
      intro q
      simp only [sum_mul]
      rw [sum_comm]
      exact congrFun (zz p q) r)
  funext z
  exact congrFun (recover (φ.injective.comp xin) (m:=l)
    (by simp [O]; omega) (fun i => f (i,z.2)) fun p => congrFun (yy p z.2.2) z.2.1) z.1

theorem recoverA (hm : m ≤ 2*d+1) {f : Coef l m a d Z} (h : ∀ p q, value φ f p q (.inl p) = 0) :
    f ∈ LinearMap.ker ((zeroA a d l m).map φ).mulVecLin := by
  apply LinearMap.mem_ker.mpr
  funext x
  refine congrFun (g:=0) (f:=fun i => ((zeroA a d l m).map φ).mulVecLin f (x.1,i)) ?_ x.2
  apply recover (φ.injective.comp yin) (by simp [O]; omega)
  intro q
  rw [← h x.1 q]
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,zeroA,Matrix.of_apply,Matrix.map_apply,
    apply_ite φ,map_zero,map_mul,map_pow,Function.comp_apply,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  unfold value
  apply sum_congr rfl
  intro i _
  rw [sum_ite_eq' _ i.2.1]
  simp only [mem_univ,if_true]
  ring

theorem recoverB (hl : l ≤ 2*a+1) {f : Coef l m a d Z} (h : ∀ p q, value φ f p q (.inr q) = 0) :
    f ∈ LinearMap.ker ((zeroB a d l m).map φ).mulVecLin := by
  apply LinearMap.mem_ker.mpr
  funext x
  refine congrFun (g:=0) (f:=fun i => ((zeroB a d l m).map φ).mulVecLin f (x.1,i)) ?_ x.2
  apply recover (φ.injective.comp xin) (by simp [O]; omega)
  intro p
  rw [← h p x.1]
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,zeroB,Matrix.of_apply,Matrix.map_apply,
    apply_ite φ,map_zero,map_mul,map_pow,Function.comp_apply,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  unfold value
  apply sum_congr rfl
  intro i _
  rw [sum_ite_eq' _ i.1]
  simp only [mem_univ,if_true]
  ring


#print axioms values_inj
#print axioms recoverA
#print axioms recoverB
end
end Harborth.ThreeOdd47.Mixed
