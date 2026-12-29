import EvenScalarKeys
import EvenScalarConsequences

/-! #204, the one-scalar reduction and consequences under the stage
identities of #202. The input contains no zero or injectivity test.
See Sequence.Laws for the stages needed in the induction. -/
namespace Harborth.EvenScalar.Grid
open Module
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d : ℕ}
variable (G : Grid K (2*a) (2*d)) (φ : Mask K (2*a) (2*d))

structure Candidate (J : Coeff K) where
  R : Sequence K
  start : R.J 0 = J
  laws : R.Laws G φ
  keys : AllTiers a d (R.F 0)
  proj : ∀ p < d, ∀ q, ∀ t ≤ a-3, ∀ l, R.F 0 p q t l = G.mom φ (R.P 0 0 p) q t l

structure Family (n : ℕ) where
  W : Submodule K (Coeff K)
  dimension : n ≤ finrank K W
  candidate : ∀ J ∈ W, G.Candidate φ J

variable {G φ} {n : ℕ} [Infinite K]
variable (ha : 3 ≤ a) (hd : 3 ≤ d) (ind : G.Independent) (bin : Binary φ)
include ha hd ind bin

def Family.translated (T : G.Family φ n) (ha : 3 ≤ a) (hd : 3 ≤ d)
    (ind : G.Independent) (bin : Binary φ) : G.Translated φ n where
  W := T.W
  dimension := T.dimension
  support := fun J h => (T.candidate J h).start ▸ (T.candidate J h).laws.zero.supp
  low := fun J h => by
    let C := T.candidate J h
    rw [← C.start]
    exact C.laws.alt 0 (fun _ l => by omega) (.inl rfl)
  high := fun J h => high_alt hd ((T.candidate J h).start ▸ (T.candidate J h).laws.zero.supp)
  brackets := fun J h => by
    let C := T.candidate J h
    rw [← C.start]
    exact C.laws.zero.brackets hd C.keys C.proj
  detect := fun J h => by
    let C := T.candidate J h
    rw [← C.start]
    exact (C.laws.detect ha hd ind bin).mp

theorem Family.bound (T : G.Family φ n) : n ≤ b a d :=
  G.dimension φ ha hd ind bin (T.translated ha hd ind bin)

theorem Family.sparse (T : G.Family φ n) {F} (split : Split φ F) (full : G.Full F) : n = 0 :=
  G.sparse_test φ ha hd (T.translated ha hd ind bin) split full

theorem Family.linear (T : G.Family φ n)
    (inj : ∀ J : Coeff K, Supported a d J → G.Brackets φ J →
      part a d J d = 0 ∧ part a d J (d+1) = 0) : n = 0 := by
  let V := T.translated ha hd ind bin
  have e : V.W = ⊥ := eq_bot_iff.mpr (by
    intro J h
    obtain ⟨z,y⟩ := inj J (V.support J h) (V.brackets J h)
    exact V.detect J h (G.X_no_strips φ J z y))
  have l := V.dimension
  rw [e] at l
  simpa using l

theorem Family.both {G' : Grid K (2*d) (2*a)} {ψ : Mask K (2*d) (2*a)}
    (T : G.Family φ n) (T' : G'.Family ψ n) (ind' : G'.Independent) (bin' : Binary ψ) :
    n ≤ min (b a d) (b d a) :=
  le_min (T.bound ha hd ind bin) (T'.bound hd ha ind' bin')

#print axioms Family.bound
#print axioms Family.sparse
#print axioms Family.linear
#print axioms Family.both
end
end Harborth.EvenScalar.Grid
