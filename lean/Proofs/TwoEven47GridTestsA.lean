import TwoEven47GridAdjust
namespace Harborth.TwoEven47.Positive
open Even47 Finset Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift Harborth.TwoEven47.Special
open Harborth.ThreeOdd47.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

open Path
variable {P : Coeff a d j} {f : Vec a d j} {D : B1 a d}

theorem raw_tests (hf : f ∈ specA D j) (hn : Normalized f P)
    (hj : j ≤ a) (h : 0 < j) (i : ℕ) (hi : i ≤ j) (e : Powers) (he : testA a d j i e) :
    M D (wz a d * tail j i (raw P) * mono e) = 0 := by
  let G : Slot a d := mono ⟨e.u+1,e.s,e.v,e.y⟩
  let H : Slot a d := mono ⟨e.u,e.s,e.v+1,e.y⟩
  have e1 : eta a d * mono e = G + H := by
    funext q p t r; simp only [Pi.add_apply,Pi.mul_apply,eta,G,H,mono,pow_succ];ring
  rw [show wz a d * tail j i (raw P) * mono e =
        Special.xi a d * tail j i (raw P) * (eta a d * mono e) by
        rw [show wz a d = Special.xi a d * eta a d from rfl];ring]
  obtain ⟨hy,hv,hs,hcase⟩ := he
  have hb : H ∈ spanOf (box a d j) := mon_mem _ (by simp only [box];omega)
  rcases hcase with hk|⟨hij,hk,hy'⟩
  · apply raw_general hf hn hj i hi
    · rw [e1];exact Submodule.add_mem _ (mon_mem _ (by simp only [box];omega)) hb
    intro p q r
    simp only [Pi.mul_apply,eta,CharTwo.add_self_eq_zero,zero_mul]
  subst i
  obtain ⟨L,hL,hF,eL⟩ := adjust h e hs hy'
  have b := raw_general hf hn hj j le_rfl (H+L) (Submodule.add_mem _ hb hL) (by
    intro p q r; simp only [Pi.add_apply,H,eL,CharTwo.add_self_eq_zero])
  have hg : G ∈ spanOf (low a d) := mon_mem _ ⟨hy',hv⟩
  rw [mul_add,map_add, low_zero hf hn hF,add_zero] at b
  rw [e1,mul_add,map_add,low_zero hf hn hg,b,add_zero]

#print axioms raw_tests
end
end Harborth.TwoEven47.Positive
