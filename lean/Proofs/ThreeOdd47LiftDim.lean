import ThreeOdd47LiftLabels
namespace Harborth.ThreeOdd47.Slot.Lim
open Finset Matrix Module LinearMap
open Harborth.Even47 (F weight)
open Harborth.EvenStage.OrderOne.Shift Harborth.SplitAll Harborth.Even47.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

theorem vanish_inv {Z : Type} [Field Z] {u : O a → Z} (hu : Function.Injective u)
    (hn : ∀ i, u i ≠ 0) (hm : a < m) (hk : a < L)
    (f : O a → Z) (h : ∀ i : Fin m, ∀ j : Fin L, ∑ p, u p ^ i.val * (u p)⁻¹ ^ j.val * f p = 0) :
    f = 0 := by
  have z : (fun p => (u p)⁻¹ ^ a * f p) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hu
    intro n
    have b : n.val < 2*a+1 := n.isLt
    by_cases low : n.val ≤ a
    · rw [← h ⟨0,by omega⟩ ⟨a-n.val,by omega⟩]
      apply sum_congr rfl;intro p _
      simp only [pow_zero,one_mul]
      conv_lhs => lhs; lhs; rhs; rw [show a = n.val+(a-n.val) by omega]
      rw [pow_add]
      field_simp [hn] <;> rw [one_div,inv_pow,mul_comm _ (f p),mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ (hn p)),mul_one]
    rw [← h ⟨n.val-a,by omega⟩ ⟨0,by omega⟩]
    apply sum_congr rfl;intro p _
    simp only [pow_zero,mul_one]
    conv_lhs => rw [show n.val=n.val-a+a by omega,pow_add]
    field_simp [hn] <;> rw [one_div,inv_pow,mul_comm _ (f p),mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ (hn p)),mul_one]
  funext p
  exact (mul_eq_zero.mp (show (u p)⁻¹ ^ a * f p = 0 from congrFun z p)).resolve_left
    (pow_ne_zero _ (inv_ne_zero (hn p)))

theorem fullB (a b j : ℕ) :
    Function.Injective (evalB (labA (a:=a) (b:=b)) (a+j) (b+1+j))ᵀ.mulVecLin := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  funext ⟨p,r⟩
  exact congrFun (vanish_inv ((emb a b).injective.comp yin)
    (fun i => (map_ne_zero_iff _ (emb a b).injective).mpr (y_ne i))
    (show b < b+1+j by omega) (show b < a+b+1 by omega) (fun i => f (i,r)) (by
      intro m n
      have z := congrFun hf (r,m,n)
      simp only [mulVecLin_apply,mulVec,dotProduct,transpose_apply] at z
      simpa [evalB,labA,Fintype.sum_prod_type,ite_mul] using z)) p

theorem fullA (a b j : ℕ) :
    Function.Injective (evalA (labB (a:=a) (b:=b)) (a+1+j) (b+j))ᵀ.mulVecLin := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  funext ⟨p,r⟩
  exact congrFun (vanish_inv ((emb a b).injective.comp xin)
    (fun i => (map_ne_zero_iff _ (emb a b).injective).mpr (x_ne i))
    (show a < a+1+j by omega) (show a < a+b+1 by omega) (fun i => f (i,r)) (by
      intro m n
      have z := congrFun hf (m,r,n)
      simp only [mulVecLin_apply,mulVec,dotProduct,transpose_apply] at z
      simpa [evalA,labB,Fintype.sum_prod_type,ite_mul] using z)) p

theorem dimA (G : B1 a b 1) (j : ℕ) :
    qA G 0 j ≤ finrank (K a b) (limA G j) := by
  rw [limA,dim_reduced]
  exact Good.specialize (incR_inj a b) (goodA labA) (goodM labA G labA_inj)
    (fun i r => goodB labA r i) (fullB a b j)

theorem dimB (G : B1 a b 1) (j : ℕ) :
    qB G 0 j ≤ finrank (K a b) (limB G j) := by
  rw [limB,dim_reduced]
  exact Good.specialize (incR_inj a b) (goodB labB) (goodM labB G labB_inj)
    (fun i r => goodA labB r i) (fullA a b j)

#print axioms dimA
#print axioms dimB
end
end Harborth.ThreeOdd47.Slot.Lim
