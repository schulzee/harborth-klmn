import Even47ZeroRec
import Even47HalfStep
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i : ℕ} {D : B1 a d} {ha : 0 < a} {J : Slot a d}
set_option maxHeartbeats 1200000

variable {p q α β : ℕ} {U : ℕ → Slot a d}

def gap (D : B1 a d) (J : Slot a d) (p q α β : ℕ) :=
  H D (J * mono ⟨p,α,q,β⟩) + hmon D J p α q β

theorem gap_step (g : Ready D ha i J) (hp : p < d) (hq : q < d)
    (he : α < a) (hl : β < a) :
    gap D J (p+1) q α β = gap D J p (q+1) α β := by
  have t := psi_split D J p α q β
  rw [vm_stage g.shape.box g.original hp he (by omega) (by omega),add_zero] at t
  have e : zSlot a d * J * mono ⟨p,α,q,β⟩ =
      J * mono ⟨p+1,α,q,β⟩ + J * mono ⟨p,α,q+1,β⟩ := by
    funext b r t l
    simp only [Pi.add_apply,Pi.mul_apply,zSlot,mono,pow_succ]; ring
  rw [e,map_add] at t
  apply CharTwo.add_eq_zero.mp
  unfold gap
  rw [add_add_add_comm,t,CharTwo.add_self_eq_zero]

theorem gap_walk (g : Ready D ha i J) (he : α < a) (hl : β < a)
    (n : ℕ) (hp : p+n ≤ d) (hq : q+n ≤ d) :
    gap D J (p+n) q α β = gap D J p (q+n) α β := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc,gap_step g (by omega) (by omega) he hl,
      ih (q:=q+1) (by omega) (by omega),show q+1+n=q+(n+1) by omega]

theorem gap_sym (g : Ready D ha i J) (hp : p ≤ d) (hq : q ≤ d)
    (he : α < a) (hl : β < a) : gap D J p q α β = gap D J q p α β := by
  rcases le_total p q with l|l
  · simpa only [Nat.add_sub_of_le l] using
      (gap_walk (p:=p) (q:=p) g he hl (q-p) (by omega) (by omega)).symm
  · simpa only [Nat.add_sub_of_le l] using
      gap_walk (p:=q) (q:=q) g he hl (p-q) (by omega) (by omega)

#print axioms gap_sym
end
end Harborth.Even47.Ordered
