import TripOneLower
import TripArcUpper

/-! The one-vertex part of Harborth's conjecture. The proof uses a grid
with the distinguished row and column identified at their common vertex.
It does not assume the Yang–Wang implication or a bipartite formula. -/
namespace Harborth.TripArc
open Harborth.MainConjecture
variable {m n : ℕ}

theorem Stars.one_lower (P : Stars 1 m n) : H 1 m n ≤ P.cr := by
  by_cases a : m ≤ 1
  · interval_cases m <;> simp [H,z]
  by_cases b : n ≤ 1
  · interval_cases n <;> simp [H,z]
  obtain ⟨i,rfl⟩ : ∃ i, m = i+1 := ⟨m-1,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j, n = j+1 := ⟨n-1,by omega⟩
  exact One.stars_lower P (by omega) (by omega)

theorem one_lower (D : Drawing 1 m n) : H 1 m n ≤ count D := by
  obtain ⟨P,h⟩ := stars D
  exact P.one_lower.trans h

theorem cr_one (m n : ℕ) : cr 1 m n = H 1 m n := by
  apply IsLeast.csInf_eq
  refine ⟨witness 1 m n,?_⟩
  rintro _ ⟨D,rfl⟩
  exact one_lower D

theorem rectilinear_one (m n : ℕ) : Upper.rectilinear 1 m n = H 1 m n :=
  le_antisymm (Upper.rectilinear_le _ _ _) ((cr_one m n).ge.trans (cr_le_rectilinear _ _ _))

theorem pl_one_lower (P : BasePaper.PL 1 m n) : H 1 m n ≤ P.cr := by
  let S : Stars 1 m n :=
    ⟨P.pos,P.inj,P.pieces,P.rev,P.path,P.regular,
      fun a b c x y _ => P.clean a b c x y,P.order,P.distinct,P.spokes⟩
  apply S.one_lower.trans
  apply Nat.div_le_div_right
  refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun d _ => ?_
  rw [Stars.wt]
  split
  · exact Nat.mod_le _ _
  · exact Nat.zero_le _

theorem ordinary_one (m n : ℕ) : BasePaper.ordinary 1 m n = H 1 m n := by
  apply IsLeast.csInf_eq
  constructor
  · obtain ⟨f,v,_,x,h⟩ := Upper.witnessX 1 m n
    exact ⟨BasePaper.PL.ofStraight v x,(BasePaper.PL.straight_count v x).trans h⟩
  · rintro _ ⟨P,rfl⟩
    exact pl_one_lower P

theorem yangWang : Bip.YangWang := fun _ m n _ _ => ordinary_one m n

theorem k1mn (m n : ℕ) :
    cr 1 m n = H 1 m n ∧ BasePaper.ordinary 1 m n = H 1 m n ∧
    Upper.rectilinear 1 m n = H 1 m n ∧
    H 1 m n = Z (m+1) (n+1) - m/2 * (n/2) :=
  ⟨cr_one m n,ordinary_one m n,rectilinear_one m n,Bip.one_formula m n⟩

#print axioms k1mn
#print axioms yangWang
end Harborth.TripArc
