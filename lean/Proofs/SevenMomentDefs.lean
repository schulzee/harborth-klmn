import SpokeCoupledTarget
import SpokeDeltaReduce
import EvenStagePath
import SpokeBalance
namespace Harborth.BasePaper.Spoke.SevenMoment
open Harborth.BasePaper.Pencil Harborth.ParallelSmallOdd Harborth.Paper1 Coupled NoPole Finset
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {d h n : ℕ}

abbrev Row := Fin 7
abbrev Col (d : ℕ) := Fin (2*d)
abbrev Pt (d : ℕ) := Row × Col d
abbrev R7 (K : Type) (d : ℕ) := Harborth.EvenStage.Pairing K 7 (2*d)

def ribbon (D : TripArc.Stars 7 (2*d) n) (K : Type) [Field K] : R7 K d :=
  fun i x j y => D.matrix K (.inl (i,x)) (.inl (j,y))

def VV (s : Row → K) (t : Col d → K) (R : R7 K d) (k : Row) (B : K → K → K) :=
  ∑ i, ∑ j, ∑ q, lagrangeWeight t i * lagrangeWeight t j * lagrangeWeight s q *
    R k i q j * B (t i) (t j)

def Moments (s : Row → K) (t : Col d → K) (R : R7 K d) (k : Row) (H : K → K → K) :=
  ∀ i j : ℕ, i ≤ d → j ≤ d+1 → VV s t R k (fun u v => (u+v)*H u v*u^i*v^j) = 0

variable [CharP K 2]
theorem difference {s : Row → K} {t : Col d → K} {R : R7 K d} {k : Row} {H : K → K → K}
    (mom : Moments s t R k H) (q : ℕ) (hq : q+1<d) :
    VV s t R k (fun u v => H u v * (u^(d-1) * v^q + u^q * v^(d-1))) = 0 := by
  let F (i j : ℕ) := VV s t R k (fun u v => H u v * (u^i * v^j))
  have step (i j : ℕ) (hi : i ≤ d) (hj : j ≤ d+1) : F (i+1) j = F i (j+1) := by
    rw [← sub_eq_zero,CharTwo.sub_eq_add,← mom i j hi hj]
    simp only [F,VV,← sum_add_distrib,pow_succ]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have move (m i j : ℕ) (hi : i+m ≤ d) (hj : j+m ≤ d+1) : F (i+m) j = F i (j+m) := by
    induction m generalizing j with
    | zero => rfl
    | succ m ih =>
      rw [← Nat.add_assoc,step (i+m) j (by omega) (by omega),ih (j+1) (by omega) (by omega),
        show j+1+m = j+(m+1) by omega]
  have eq : F (d-1) q = F q (d-1) := by
    simpa only [show q+(d-1-q) = d-1 by omega] using move (d-1-q) q q (by omega) (by omega)
  rw [← sub_self (F q (d-1)),CharTwo.sub_eq_add]
  conv_rhs => lhs; rw [← eq]
  simp only [VV,F,mul_add,sum_add_distrib]
end
end Harborth.BasePaper.Spoke.SevenMoment
