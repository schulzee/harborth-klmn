import PencilStarRank
import PencilTransfer

/-! The two mixed parity reductions have no spectral assumption. -/
namespace Harborth.TripArc
open Harborth.Chain Harborth.MainConjecture Harborth.BasePaper Harborth.BasePaper.Pencil
variable {x y z : ℕ}

theorem ruleA (hx : O x) (hy : E y) (hz : O z) (i : ConditionI x y z) : B Good x y z := by
  obtain ⟨a,rfl⟩ := oddRep hx
  obtain ⟨b,rfl⟩ := oddRep hz
  obtain ⟨c,rfl⟩ := evenRep hy
  intro w g
  rw [H_comm_12,H_comm_13,H_comm_12]
  apply lowerA (transfer.two i) _ _ w (swap (rev (swap g)))
  · intro D v
    apply starRanks.sym <;> rcases v with _|(_|_) <;> (try simp [cap,degree]) <;> omega
  · intro D v eq
    apply starRanks.odd <;> rcases v with _|(_|_) <;> simp [cap,degree] at * <;> omega

theorem ruleB (hx : O x) (hy : E y) (hz : E z)
    (i : ConditionI x z (y-1)) (j : ConditionI x y (z-1)) : B Good x y z := by
  obtain ⟨a,rfl⟩ := oddRep hx
  obtain ⟨b,rfl⟩ := evenRep hy
  obtain ⟨c,rfl⟩ := evenRep hz
  rw [show 2*(b+1)-1 = 2*b+1 by omega] at i
  rw [show 2*(c+1)-1 = 2*c+1 by omega] at j
  rintro w ⟨P,rfl⟩
  obtain ⟨D,hw⟩ := stars P
  let := charTwo (2*a+1) (2*(b+1)) (2*(c+1))
  let := Pencil.infinite (l:=2*a+1) (m:=2*(b+1)) (n:=2*(c+1)) (by omega)
  have data : ∃ W : BData (Field3 (2*a+1) (2*(b+1)) (2*(c+1))) a b c (count P),
      Nonempty (Opposite W.diag ((2*a+1)*(c+1))) := by
    apply dataB _ D hw (transfer.oneP i D) (transfer.oneQ j D)
    · intro v
      apply starRanks.sym <;> rcases v with _|(_|_) <;> (try simp [cap,degree]) <;> omega
    · intro j
      apply starRanks.odd <;> (try simp [degree]) <;> omega
    · intro i
      apply starRanks.pairs <;> omega
  obtain ⟨W,⟨p⟩⟩ := data
  exact boundB W p

def RuleC : Prop := ∀ {x y z}, O x → O y → O z → 3 ≤ z →
  ConditionI x (z-1) y → B Good x y z

theorem model_of_c (c : RuleC) : Model Good ConditionI where
  swap := swap
  rev := rev
  restrict := restrict
  symI := transfer.symI
  a := ruleA
  b := ruleB
  c := c

theorem ruleC_of_projective (h : Projective ConditionI) : RuleC :=
  h.geometry.model.c

#print axioms ruleA
#print axioms ruleB
#print axioms model_of_c
end Harborth.TripArc
