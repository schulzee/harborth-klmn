import TwoEven47GridNarrow
namespace Harborth.TwoEven47.Positive
open Even47 Finset Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift Harborth.TwoEven47.Special
open Harborth.ThreeOdd47.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

open Path
variable {P : Coeff a d j} {f : Vec a d j} {D : B1 a d}

def raw (P : Coeff a d j) (i : ℕ) := kappa P (j-i)
theorem cumul_sum (P : Coeff a d j) (m : ℕ) :
    cumul P m = ∑ h ∈ range (m+1), V a d ^ h * kappa P (m-h) := by
  induction m with
  | zero => simp [cumul]
  | succ m ih =>
    rw [sum_range_succ',cumul,ih,mul_sum,add_comm]
    simp only [pow_zero,one_mul,Nat.sub_zero,Nat.add_sub_add_right,pow_succ',mul_assoc]

theorem tail_eq (P : Coeff a d j) {i : ℕ} (hi : i ≤ j) :
    tail j i (raw P) = cumul P (j-i) := by
  simp only [tail,cumul_sum,raw,Nat.sub_sub,show j+1-i=j-i+1 by omega]

theorem free_corr (hf : f ∈ specA D j) (hn : Normalized f P) (hj : j ≤ a)
    (m : ℕ) {C : Slot a d} (hC : C ∈ spanOf (narrow a d))
    {L : Slot a d} (hL : L ∈ spanOf (box a d j)) (hd : ∀ p q r, L q p q r = 0) :
    M D ((conv (numerator P) m + C) * L) = 0 := by
  rw [mul_comm, mul_add,map_add,extract (rational_zero hn hf hj L hL hd),zero_add]
  apply product_free D hL hC
  simp only [narrow,box,short];intros;omega

theorem raw_general (hf : f ∈ specA D j) (hn : Normalized f P) (hj : j ≤ a)
    (i : ℕ) (hi : i ≤ j) (L : Slot a d) (hL : L ∈ spanOf (box a d j))
    (hd : ∀ p q r, L q p q r = 0) : M D (Special.xi a d * tail j i (raw P) * L) = 0 := by
  rw [tail_eq P hi, ← num_correct hf hn _ (Nat.sub_le _ _)]
  exact free_corr hf hn hj _ (narrow_mem P (Nat.sub_le _ _)) hL hd

#print axioms raw_general
end
end Harborth.TwoEven47.Positive
