import TwoEven47GridBoth
import TwoEven47GridMiddle
namespace Harborth.TwoEven47.Special
open Even47 Finset Matrix Module LinearMap Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift
open Harborth.ThreeOdd47.Slot.Lim (Good reduced dim_reduced apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 600000

open Path Harborth.TwoEven47.Grid
variable {D : B1 a d} {v : Small a d j}

theorem low_box (hv : v ∈ limA D j) (hd : 0 < d)
    (L : Slot a d) (g : L ∈ coreSpace a d ⊔ ASpace a d) :
    form D (X a d j v) L = 0 := by
  have l : coreSpace a d ⊔ ASpace a d ≤ spanOf (fun e => core a d e ∨ fringeA a d e) :=
    sup_le (lift_span fun _ => Or.inl) (lift_span fun _ => Or.inr)
  apply LinearMap.mem_ker.mp
  suffices w : spanOf (fun e => core a d e ∨ fringeA a d e) ≤ ker (form D (X a d j v)) from w (l g)
  apply Submodule.span_le.mpr
  rintro _ ⟨e,he,rfl⟩
  apply LinearMap.mem_ker.mpr
  unfold core fringeA at he
  rw [fold,row_X hv (by omega),col_below hv (by omega)]
  have z : atB D 0 e.y e.v e.u = 0 := by simp [atB]
  rw [z,add_zero]
  split
  · obtain ⟨f,hf,k⟩ := representative D hv
    exact low_test hf k hd (by omega) (by omega) (by omega)
  simp [atA]

theorem high_box (hv : v ∈ limA D j) (ha : 0 < a)
    (L : Slot a d) (g : L ∈ BSpace a d) :
    form D (X a d j v + Y a d j v) L = 0 := by
  apply LinearMap.mem_ker.mp
  suffices w : BSpace a d ≤ ker (form D (X a d j v + Y a d j v)) from w g
  apply Submodule.span_le.mpr
  rintro _ ⟨e,he,rfl⟩
  apply LinearMap.mem_ker.mpr
  unfold fringeB at he
  rw [fold,show e.s = a-1 by omega,row_both hv (by omega),col_both hv ha]
  obtain ⟨f,hf,k⟩ := representative D hv
  have t := high_test hf k ha (show e.y < a+j by omega)
    (show e.v+1 < d+j by omega) (show e.u < d by omega)
  by_cases h : e.u+1=d
  · simpa only [h,if_true] using t
  simpa [h,atA] using t

#print axioms low_box
#print axioms high_box
end
end Harborth.TwoEven47.Special
