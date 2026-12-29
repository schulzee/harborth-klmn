import TwoEven47GridDiag
namespace Harborth.TwoEven47.Positive
open Even47 Finset Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift Harborth.TwoEven47.Special
open Harborth.ThreeOdd47.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

open Path
variable {P : Coeff a d j} {f : Vec a d j} {D : B1 a d}

theorem pow_add_of_sub_min {k : Type} [Field k] (x : k) (n a : ℕ) :
    x^(n-a) * x^(min n a) = x^n := by rw [← pow_add];congr 1;omega

def narrow (a d : ℕ) (e : Powers) :=
  e.s ≤ a ∧ e.y < a ∧ e.u < d ∧ e.v+2 ≤ d

theorem replace_corr (P : Coeff a d j) (m : ℕ) :
    ∃ L ∈ spanOf (narrow a d), ∀ p q t, L q p t p = correction P m q p t p := by
  unfold correction
  have h := second_mem P m
  generalize second P m = S at *
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨e,he,rfl⟩ := h
    unfold shiftBox at he
    obtain ⟨c,hc⟩ := interp_pow (s_injective (a:=a) (d:=d)) (e.s+1+e.y)
    refine ⟨∑ r : A a, c r • mono ⟨e.u,r.val-(a-1),e.v,min r.val (a-1)⟩,
      Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (mon_mem _ ?_),?_⟩
    · simp only [narrow];omega
    intro p q t
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply,xp,mono]
    calc
      _ = (∑ r : A a, c r * s p ^ r.val) * (u q ^ e.u * u t ^ e.v) := by
        rw [sum_mul]
        apply sum_congr rfl; intro r _
        rw [← pow_add_of_sub_min (s (d:=d) p) r.val (a-1)]
        ring
      _ = _ := by rw [hc];simp only [pow_add,pow_one];ring
  | zero => exact ⟨0,Submodule.zero_mem _,by simp⟩
  | add f g _ _ h k =>
    obtain ⟨L,hL,l⟩ := h
    obtain ⟨R,hR,r⟩ := k
    exact ⟨L+R,Submodule.add_mem _ hL hR,by simp only [mul_add,Pi.add_apply,l,r,implies_true]⟩
  | smul c f _ h =>
    obtain ⟨L,hL,l⟩ := h
    exact ⟨c • L,Submodule.smul_mem _ c hL,by simp only [mul_smul_comm,Pi.smul_apply,l,implies_true]⟩
#print axioms replace_corr
end
end Harborth.TwoEven47.Positive
