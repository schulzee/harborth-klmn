import ThreeOdd47ZeroTests
import ThreeOdd47ZeroDivide
namespace Harborth.ThreeOdd47.Slot.Lim
open Finset Module
open Harborth.Even47 (weight)
noncomputable section
variable {a b : ℕ} (G : B1 a b 1)
theorem mix_left {P Q : Poly a b} (hp : P ∈ smallB a b) (hq : Q ∈ smallA a b) :
    fold (leftK G) (wz * (mono 0 0 0 b * Q) * (mono 0 0 a 0 * P)) =
      cutA G (xi * (mono 0 0 a 0 * top P) * Q) := by
  unfold smallA at hq
  unfold smallB at hp
  induction hp using Submodule.span_induction with
  | mem f m =>
    obtain ⟨i,j,k,l,h,rfl⟩ := m
    obtain ⟨hi,hj,rfl,hl⟩ := h
    have aux : xi * (mono 0 0 a 0 * mono i j 0 0) * Q ∈ span a b (fun _ _ _ t => t=0) := by
      rw [mono_mul]
      exact span_mul (span_mul (R:=fun _ _ _ t => t=0) xi_mem
        (mono_mem (P:=fun _ _ _ t => t=0) rfl) (by intros; omega)) hq (by intros; omega)
    have eq : wz * (mono 0 0 0 b * Q) * (mono 0 0 a 0 * mono i j 0 l) =
        eta * (xi * (mono 0 0 a 0 * mono i j 0 0) * Q) * mono 0 0 0 (b+l) := by
      change xi * eta * _ * _ = _
      simp only [mono,pow_add,pow_zero]; ring
    rw [eq,cutA_pick G aux (by omega),top_mono]
    split_ifs <;> first | rfl | omega | simp
  | zero => simp
  | add _ _ _ _ u v => simp only [map_add,mul_add,add_mul,u,v]
  | smul c _ _ u => simp only [map_smul,mul_smul_comm,smul_mul_assoc,u]

theorem mix_right (H : ZeroTests G) {f : Vec0 a b} (hf : f ∈ limB G 0)
    {P Q : Poly a b} (hp : P ∈ smallB a b) (hp' : lead0 f = eta * P) (hq : Q ∈ smallA a b) :
    fold (rightK G) (wz * (mono 0 0 0 b * Q) * (mono 0 0 a 0 * P)) +
      cutA G (xi * wide0 f * Q) = 0 := by
  unfold smallA at hq
  unfold smallB at hp
  induction hq using Submodule.span_induction with
  | mem q m =>
    obtain ⟨i,j,k,l,h,rfl⟩ := m
    obtain ⟨hi,hj,hk,rfl⟩ := h
    have aux : eta * P * mono i j 0 b ∈ span a b (fun _ _ s _ => s=0) :=
      span_mul (span_mul (R:=fun _ _ s _ => s=0) eta_mem hp (by intros; omega))
        (mono_mem (P:=fun _ _ s _ => s=0) rfl) (by intros; omega)
    have eq : wz * (mono 0 0 0 b * mono i j k 0) * (mono 0 0 a 0 * P) =
        xi * (eta * P * mono i j 0 b) * mono 0 0 (a+k) 0 := by
      change xi * eta * _ * _ = _
      simp only [mono,pow_add,pow_zero]; ring
    rw [eq,cutB_pick G aux (by omega),← hp',cutB_test,cutA_test]
    simp only [show a+k+1=2*a ↔ k+1=a by omega]
    exact H.high f hf i j k hi hj hk
  | zero => simp
  | add _ _ _ _ u v =>
    simp only [map_add,mul_add,add_mul]
    rw [add_add_add_comm,u,v,zero_add]
  | smul c _ _ u => simp only [map_smul,mul_smul_comm,smul_mul_assoc,← smul_add,u,smul_zero]

#print axioms mix_left
#print axioms mix_right
end
end Harborth.ThreeOdd47.Slot.Lim
