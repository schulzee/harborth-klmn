import TwoOdd47LiftGoal
import ThreeOdd47CorrectionDivide
namespace Harborth.TwoOdd47
open Finset Harborth.ThreeOdd47 Harborth.ThreeOdd47.Slot
open Harborth.ThreeOdd47.Slot.Lim (diagA diagB)
noncomputable section
variable {a b i j k g h : ℕ} {G : B1 a b 1} {S T : Tail a b}
set_option maxHeartbeats 1400000

open Harborth.ThreeOdd47.Slot.Lim (remA remB projected_clear projected_span x_ne y_ne)
theorem pivotA {X Y S : ℕ} (hy : Y+j ≤ b)
    (h : (S < a ∧ X+j ≤ a) ∨ (S = a ∧ X ≤ a)) :
    ∃ U ∈ span a b (fun x y s t => y+j≤b ∧ t=b ∧ s<a ∧ x+j<a),
      mono X Y S b = xi * U + mono (X+S-a) Y (min a (X+S)) b := by
  induction X generalizing S with
  | zero =>
    refine ⟨0,Submodule.zero_mem _,?_⟩
    rw [mul_zero,zero_add,zero_add,Nat.sub_eq_zero_of_le (by omega),min_eq_right (by omega)]
  | succ X ih =>
    by_cases e : S = a
    · subst S
      exact ⟨0,Submodule.zero_mem _,by rw [mul_zero,zero_add,Nat.add_sub_cancel,min_eq_left (by omega)]⟩
    obtain ⟨U,hu,z⟩ := ih (S:=S+1) (by omega)
    refine ⟨mono X Y S b + U,Submodule.add_mem _ (mono_mem (by omega)) hu,?_⟩
    rw [show X+1+S=X+(S+1) by omega,mul_add,add_assoc,←z]
    have step : (xi : Poly a b) * mono X Y S b =
        mono (X+1) Y S b + mono X Y (S+1) b := by
      simp only [xi,mono,pow_succ];ring
    rw [step,add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem divideA (_ha : 2 ≤ a) (_hb : 2 ≤ b) : DivideA a b := by
  intro j hj hj' D hd diag
  refine projected_clear (E:=xi) (R:=remA) (projected_span hd ?_)
    (fun p => diag p.1 p.2 p.2)
    (fun p => by simp [atPair,xi,CharTwo.add_self_eq_zero])
    (fun p => y p.2^b) (fun p => pow_ne_zero _ (y_ne _)) ?_
  · rintro x y s t ⟨hy,eq,h⟩; subst t
    obtain ⟨U,hu,z⟩ := pivotA (a:=a) (b:=b) hy h
    exact ⟨U,hu,⟨x+s,by omega⟩,⟨y,by omega⟩,z⟩
  intro p q i k
  rw [remA,at_mono]
  conv_rhs => rw [show i.val = (i.val-a)+min a i.val by omega,pow_add]
  ring

#print axioms divideA


theorem pivotB {X Y S : ℕ} (hy : Y+j ≤ a)
    (h : (S < b ∧ X+j ≤ b) ∨ (S = b ∧ X ≤ b)) :
    ∃ U ∈ span a b (fun x y s t => x+j≤a ∧ s=a ∧ t<b ∧ y+j<b),
      mono Y X a S = eta * U + mono Y (X+S-b) a (min b (X+S)) := by
  induction X generalizing S with
  | zero =>
    refine ⟨0,Submodule.zero_mem _,?_⟩
    rw [mul_zero,zero_add,zero_add,Nat.sub_eq_zero_of_le (by omega),min_eq_right (by omega)]
  | succ X ih =>
    by_cases e : S = b
    · subst S
      exact ⟨0,Submodule.zero_mem _,by rw [mul_zero,zero_add,Nat.add_sub_cancel,min_eq_left (by omega)]⟩
    obtain ⟨U,hu,z⟩ := ih (S:=S+1) (by omega)
    refine ⟨mono Y X a S + U,Submodule.add_mem _ (mono_mem (by omega)) hu,?_⟩
    rw [show X+1+S=X+(S+1) by omega,mul_add,add_assoc,←z]
    have step : (eta : Poly a b) * mono Y X a S =
        mono Y (X+1) a S + mono Y X a (S+1) := by
      simp only [eta,mono,pow_succ];ring
    rw [step,add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem divideB (_ha : 2 ≤ a) (_hb : 2 ≤ b) : DivideB a b := by
  intro j hj hj' D hd diag
  refine projected_clear (E:=eta) (R:=remB) (projected_span hd ?_)
    (fun p => diag p.1 p.2 p.1)
    (fun p => by simp [atPair,eta,CharTwo.add_self_eq_zero])
    (fun p => x p.1^a) (fun p => pow_ne_zero _ (x_ne _)) ?_
  · rintro x y s t ⟨hy,eq,h⟩; subst s
    obtain ⟨U,hu,z⟩ := pivotB (a:=a) (b:=b) hy h
    exact ⟨U,hu,⟨x,by omega⟩,⟨y+t,by omega⟩,z⟩
  intro p q i k
  rw [remB,at_mono]
  conv_rhs => rw [show k.val = (k.val-b)+min b k.val by omega,pow_add]
  ring

#print axioms divideB


end
end Harborth.TwoOdd47
