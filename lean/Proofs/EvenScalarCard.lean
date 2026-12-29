import EvenScalarConcrete
/-! #204 Theorems 1, 2, 6 and 8 relative to #202. StageInputs records
the precise remaining #202 moments and division steps on a translated
solution. No vanishing, one-scalar equivalence, or injectivity hypothesis
appears in StageInputs. -/
namespace Harborth.EvenScalar.Grid
open Harborth.Paper1 Harborth.Paper2 Module
noncomputable section
variable {K : Type} [Field K] {a d n : ℕ}
variable (G : Grid K (2*a) (2*d)) (φ : Mask K (2*a) (2*d))
variable (ψ : Fin (2*d) → Fin (2*a) → Fin (2*d) → K)
variable (T : Fin (2*a) → Tournament (Fin (2*d)))

/-- The integer n is the dimension on the original support. -/
structure Transfer (n : ℕ) where
  W : Submodule K (Coeff K)
  dimension : n ≤ finrank K W
  terms : ∀ J ∈ W, ℕ → Coeff K
  start : ∀ J h, terms J h 0 = J
  stages : ∀ J h, G.StageInputs φ ψ T (terms J h)

variable {G φ ψ T} [CharP K 2] [Infinite K]
variable (ha : 3 ≤ a) (hd : 3 ≤ d) (ind : G.Independent) (bin : Binary φ)

def Transfer.family (B : G.Transfer φ ψ T n) (ha : 3 ≤ a) (hd : 3 ≤ d)
    (ind : G.Independent) (bin : Binary φ) : G.Family φ n where
  W := B.W
  dimension := B.dimension
  candidate J h :=
    let C := ((B.stages J h).premises ha hd ind bin).candidate ha hd
    ⟨C.R,C.start.trans (B.start J h),C.laws,C.keys,C.proj⟩

include ha hd ind bin
theorem Transfer.common (B : G.Transfer φ ψ T n)
    (inj : ∀ J U, Supported a d J → G.Equations φ (comparison T) J U →
      part a d J d = 0 ∧ part a d J (d+1) = 0) : n = 0 := by
  apply (B.family ha hd ind bin).common_rows ha hd ind bin _ inj
  intro J h
  let j := B.terms J h
  have E := B.stages J h
  have init : (G.run φ ψ T j).Before G φ 0 := fun _ lt => by omega
  have alt := E.exchange 0 init E.supp.start
  have pre := common_of_stage ha hd ind T E.supp.start alt (E.A 0 init (.inl rfl) E.supp.start)
  refine ⟨G.nextRows (j 0),?_⟩
  change G.Common (comparison T) J (G.rowMoments T (j 0)) (G.nextRows (j 0))
  exact (congrArg (fun X => G.Common (comparison T) X (G.rowMoments T (j 0))
    (G.nextRows (j 0))) (B.start J h)).mp pre

theorem Transfer.sparse (B : G.Transfer φ ψ T n) {F} (split : Split φ F) (full : G.Full F) :
    n = 0 := (B.family ha hd ind bin).sparse ha hd ind bin split full

theorem Transfer.bound (B : G.Transfer φ ψ T n) :
    n ≤ b a d := (B.family ha hd ind bin).bound ha hd ind bin

theorem Transfer.both {G' : Grid K (2*d) (2*a)} {φ' : Mask K (2*d) (2*a)}
    {ψ' : Fin (2*a) → Fin (2*d) → Fin (2*a) → K}
    {T' : Fin (2*d) → Tournament (Fin (2*a))}
    (B : G.Transfer φ ψ T n) (B' : G'.Transfer φ' ψ' T' n)
    (ind' : G'.Independent) (bin' : Binary φ') :
    n ≤ min (b a d) (b d a) :=
  le_min (B.bound ha hd ind bin) (B'.bound hd ha ind' bin')

#print axioms StageInputs.detect
#print axioms Transfer.common
#print axioms Transfer.sparse
#print axioms Transfer.both
end
end Harborth.EvenScalar.Grid
