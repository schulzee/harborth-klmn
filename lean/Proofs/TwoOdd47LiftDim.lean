import TwoOdd47LiftGoal
namespace Harborth.TwoOdd47
open Harborth.ThreeOdd47 Harborth.ThreeOdd47.Slot
open Harborth.ThreeOdd47.Slot.Lim (diagA diagB topA topB inside S Tm labA labB
  evalA evalB moment reduced Normalized Vect Coeff raw emb tau Ext Index value)
open Finset Matrix Module LinearMap
open Harborth.Even47 (F weight)
open Harborth.EvenStage.OrderOne.Shift Harborth.SplitAll Harborth.Even47.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

open Harborth.ThreeOdd47.Slot.Lim (vanish_inv Good incR_inj goodA goodB goodM labA_inj labB_inj
  dim_reduced x_ne y_ne)
theorem fullB (a b j : ℕ) (hj : 1 ≤ j) :
    Function.Injective (evalB (labA (a:=a) (b:=b)) (a+j) (b+j))ᵀ.mulVecLin := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  funext ⟨p,r⟩
  exact congrFun (vanish_inv ((emb a b).injective.comp yin)
    (fun i => (map_ne_zero_iff _ (emb a b).injective).mpr (y_ne i))
    (show b < b+j by omega) (show b < a+b+1 by omega) (fun i => f (i,r)) (by
      intro m n
      have z := congrFun hf (r,m,n)
      simp only [mulVecLin_apply,mulVec,dotProduct,transpose_apply] at z
      simpa [evalB,labA,Fintype.sum_prod_type,ite_mul] using z)) p

theorem fullA (a b j : ℕ) (hj : 1 ≤ j) :
    Function.Injective (evalA (labB (a:=a) (b:=b)) (a+j) (b+j))ᵀ.mulVecLin := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  funext ⟨p,r⟩
  exact congrFun (vanish_inv ((emb a b).injective.comp xin)
    (fun i => (map_ne_zero_iff _ (emb a b).injective).mpr (x_ne i))
    (show a < a+j by omega) (show a < a+b+1 by omega) (fun i => f (i,r)) (by
      intro m n
      have z := congrFun hf (m,r,n)
      simp only [mulVecLin_apply,mulVec,dotProduct,transpose_apply] at z
      simpa [evalA,labB,Fintype.sum_prod_type,ite_mul] using z)) p

theorem dimA (G : B1 a b 1) (j : ℕ) (hj : 1 ≤ j) :
    sigmaA G 0 j ≤ finrank (K a b) (limA G j) := by
  rw [limA,dim_reduced]
  exact Good.specialize (incR_inj a b) (goodA labA) (goodM labA G labA_inj)
    (fun i r => goodB labA r i) (fullB a b j hj)

theorem dimB (G : B1 a b 1) (j : ℕ) (hj : 1 ≤ j) :
    sigmaB G 0 j ≤ finrank (K a b) (limB G j) := by
  rw [limB,dim_reduced]
  exact Good.specialize (incR_inj a b) (goodB labB) (goodM labB G labB_inj)
    (fun i r => goodA labB r i) (fullA a b j hj)

#print axioms dimA
#print axioms dimB
end
end Harborth.TwoOdd47

