import Even47RowSteps
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i : ℕ} {D : B1 a d} {ha : 0 < a} {J : Slot a d}
set_option maxHeartbeats 1200000

open Harborth.EvenStage.General

def matchTail (a d i n : ℕ) : Slot a d :=
  ∑ b ∈ range (n-a-i), ((2*i+b).choose b : K a d) • mono ⟨0,n-(2*i+1)-b,0,b⟩

theorem match_poly (a d i n : ℕ) (hi : i ≤ a) (hn : a+i < n) :
    matchTail a d i n = source a d (a-i) * rowPoly a d (i+1+i) (n-a-i-1) := by
  funext k r b t
  simp only [matchTail,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mono,Pi.mul_apply,
    source,rowPoly,polyPart,pow_zero,one_mul,mul_one,mul_sum]
  rw [show n-a-i-1+1=n-a-i by omega]
  apply sum_congr rfl; intro l hl
  rw [mem_range] at hl
  rw [series,if_neg (by omega),show i+1+i-1=2*i by omega,
    show n-(2*i+1)-l=(a-i)+(n-a-i-1-l) by omega,pow_add]; ring

theorem row_difference (a d i n : ℕ) (hi : i ≤ a) :
    wSlot a d ^ i * matchTail a d i n + rightTail a d i n ∈
      spanOf (rowLow a (n-i-1)) := by
  by_cases hn : a+i < n
  · rw [match_poly a d i n hi hn,← rowFactor_succ]
    have eq : rowFactor a d (i+1) n = source a d a * rowPoly a d (i+1) (n-a-i-1) := by
      funext k r b t
      simp [rowFactor,source,mono,rowPoly,atomPart,show i+1 ≤ n-a by omega,Nat.sub_sub,Nat.add_assoc]
    rw [eq]
    have h := poly_steps a d (a-i) i (i+1) (n-a-i-1)
    rwa [Nat.sub_add_cancel hi,show a-i+(n-a-i-1)+i=n-i-1 by omega] at h
  · simp [matchTail,rightTail,show n-a-i=0 by omega]

#print axioms row_difference
end
end Harborth.Even47.Ordered
