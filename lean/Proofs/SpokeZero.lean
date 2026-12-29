import SpokeZeroLeading
import SpokeZeroMatrix
import SpokeBasisEnd
import PencilTransfer

/-! The a = 0 case of the projective Condition I, including h = 0.
The a = 1 case uses the same coefficient extraction to first order. -/
namespace Harborth.BasePaper.Spoke
open Harborth.ParallelSmallOdd Pencil
noncomputable section

theorem leading_of_failure {d h : ℕ} (D : TripArc.Stars 3 (2*d) (2*h+1))
    (bad : ¬ Joint (generic 3 (2*d) (2*h+1)) D 1 d h) :
    ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (_ : Infinite K)
      (G : Grid K 3 (2*d)) (z : Fin (2*h+1) → K),
      Function.Injective z ∧ ∃ F0 F1 : Index 1 d h → Index 1 d h → K,
        Leading G z D F0 F1 := by
  obtain ⟨K,field,ch,inf,G,z,_,ht,hz,F,ne,sym,diag,tests⟩ :=
    polynomial_obstruction (a:=1) D bad
  exact ⟨K,field,ch,inf,G,z,hz,_,_,leading G z D ht F ne sym diag tests⟩

theorem singleton (d h : ℕ) (hd : 0 < d) :
    Valid 1 (2*d) (2*h+1) 0 d h := by
  intro D
  by_contra bad
  obtain ⟨K,field,ch,inf,G,z,_,_,hz,F,ne,sym,diag,tests⟩ :=
    polynomial_obstruction (a:=0) D bad
  have L := leading_spokes G z D F ne sym diag tests
  exact L.ne (zero_matrix G D hd hz _ L.zero)

theorem one (b c : ℕ) : Valid 1 (2*b+1) (2*(c+1)) 0 b (c+1) :=
  (singleton (c+1) b (Nat.succ_pos c)).bc

theorem condition_one (b c : ℕ) : ConditionI 1 (2*(c+1)) (2*b+1) :=
  (condition_iff 0 b (c+1)).mpr (one b c)

#print axioms leading_of_failure
#print axioms condition_one
end
end Harborth.BasePaper.Spoke
