import TwoEven47GridTrim
import TwoEven47GridLinear
namespace Harborth.TwoEven47.Positive
open Even47 Finset Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift Harborth.TwoEven47.Special
open Harborth.ThreeOdd47.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

open Path
variable {P : Coeff a d j} {f : Vec a d j} {D : B1 a d}

def from_regular (hj : 0 < j) (ha : j ≤ a) (hd : 0 < d)
    (P : ↥(regular D j)) : ReadyA D j (fun i => trim a d i (raw P.val i)) where
  e := raw P.val
  same := by intro i h; rw [trim,if_neg (by omega)];rfl
  correction := (trimmed_memA (before_mem P.val hj hd 0 (by omega))).2
  tests := by
    obtain ⟨f,hf,hn⟩ := P.property
    exact raw_tests hf hn ha hj
  general := by
    obtain ⟨f,hf,hn⟩ := P.property
    exact raw_general hf hn ha

theorem make (ha : 2 ≤ a) (hd : 2 ≤ d) (D : B1 a d) :
    ∃ A : ALifts D, ∀ j x, extendA (A.readyA j x) := by
  choose S hS using section_exists D
  have pos (j : Level a d) : 0 < j.val := (mem_Icc.mp j.property).1
  have le (j : Level a d) : j.val ≤ a := by have := (mem_Icc.mp j.property).2;omega
  refine ⟨{
    eA := fun j i => (trim a d i).comp ((rawLin a d j.val i).comp
      ((regular D j.val).subtype.comp (S j.val)))
    shapeA := fun j i hi x =>
      (trimmed_memA (before_mem (S j.val x).val (pos j) (by omega) i hi)).1
    topA := ?_
    readyA := fun j x => from_regular (pos j) (le j) (by omega) (S j.val x)
  },?_⟩
  · intro j x
    change trim a d j.val (raw (S j.val x).val j.val) = _
    rw [trim,if_neg (pos j).ne',LinearMap.id_apply,raw,Nat.sub_self,kappa,first,second_zero,hS]
  · intro j x
    obtain ⟨f,hf,hn⟩ := (S j.val x).property
    exact extended hf hn (le j) _ rfl

#print axioms make
end
end Harborth.TwoEven47.Positive
