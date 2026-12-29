import TwoEven47GridRect
import TwoEven47GridMatrix
namespace Harborth.TwoEven47.Special
open Even47 Finset Matrix Module LinearMap Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift
open Harborth.ThreeOdd47.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

theorem fullA (ha : 0 < a) (hd : 0 < d) (j : ℕ) :
    Function.Injective (rhsA' (labA (a:=a) (d:=d)) j).mulVecLin := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  funext ⟨r,p⟩
  exact congrFun (vanish_rect ((emb a d).injective.comp u_injective)
    (fun i => (map_ne_zero_iff _ (emb a d).injective).mpr (u_ne i))
    (show 0 < d+j by omega) (show 0 < a+d by omega) (by omega)
    (fun i => f (r,i)) (by
      intro m n
      have z := congrFun hf (r,m,n)
      simp only [mulVecLin_apply,mulVec,dotProduct,rhsA',of_apply,Fintype.sum_prod_type,
        ite_mul,zero_mul,Pi.zero_apply] at z
      rw [sum_comm] at z
      simpa [labA] using z)) p

theorem fullB (ha : 0 < a) (hd : 0 < d) (j : ℕ) :
    Function.Injective (rhsB' (labB (a:=a) (d:=d)) j).mulVecLin := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  funext ⟨r,p⟩
  exact congrFun (vanish_rect ((emb a d).injective.comp s_injective)
    (fun i => (map_ne_zero_iff _ (emb a d).injective).mpr (s_ne i))
    (show 0 < a+j by omega) (show 0 < a+d by omega) (by omega)
    (fun i => f (r,i)) (by
      intro m n
      have z := congrFun hf (m,r,n)
      simp only [mulVecLin_apply,mulVec,dotProduct,rhsB',of_apply,Fintype.sum_prod_type,
        ite_mul,zero_mul,Pi.zero_apply] at z
      rw [sum_comm] at z
      simpa [labB] using z)) p

#print axioms fullA
#print axioms fullB
end
end Harborth.TwoEven47.Special
