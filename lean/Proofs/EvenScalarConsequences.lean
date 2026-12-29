import EvenScalarExtension
import EvenStageDelete

/-! #204 Theorem 8 and Theorem 6, relative to the support transfer and
stage identities isolated below. #202 deletion itself is proved, not
assumed. -/
namespace Harborth.EvenScalar.Grid
open Module
noncomputable section
variable {K E : Type} [Field K] [Field E] {a d : ℕ}
variable (G : Grid K (2*a) (2*d)) (φ : Mask K (2*a) (2*d))

structure Translated (n : ℕ) where
  W : Submodule K (Coeff K)
  dimension : n ≤ finrank K W
  support : ∀ J ∈ W, Supported a d J
  low : ∀ J ∈ W, Alternating a J (d-2)
  high : ∀ J ∈ W, Alternating a J (d-1)
  brackets : ∀ J ∈ W, G.Brackets φ J
  detect : ∀ J ∈ W, G.X φ J = 0 → J = 0

variable [CharP K 2]
theorem reduction (ha : 3 ≤ a) (ind : G.Independent) (bin : Binary φ)
    {n} (T : G.Translated φ n) : G.Reduction φ T.W :=
  ⟨T.support,T.low,fun J h z =>
    G.extend_U φ ind bin (T.support J h) ha z (T.brackets J h),T.detect⟩

variable [Infinite K]
theorem dimension (ha : 3 ≤ a) (hd : 3 ≤ d) (ind : G.Independent) (bin : Binary φ)
    {n} (T : G.Translated φ n) : n ≤ b a d :=
  T.dimension.trans (G.bound φ ha hd (G.reduction φ ha ind bin T))

omit [Infinite K] in
theorem sparse_test (ha : 3 ≤ a) (hd : 3 ≤ d)
    {n} (T : G.Translated φ n) {F} (split : Split φ F) (full : G.Full F) : n = 0 := by
  have e : T.W = ⊥ := eq_bot_iff.mpr (fun J h => T.detect J h
    (G.X_sparse φ ha hd split full (T.support J h) (T.low J h) (T.high J h) (T.brackets J h)))
  have l := T.dimension
  rw [e] at l
  simpa using l

open Harborth.EvenStage
variable [Algebra K E]
variable (D : Data E (2*a+1) (2*d)) (p : Fin (2*a+1)) (S : Data K (2*a) (2*d))
variable (emb : Data.Embedded (D.remove p) S) (ho : orthogonal D.matrix) (hs : orthogonal S.matrix)
variable {P : Pairing E (2*a+1) (2*d)} (hp : Path P) {Q : Pairing K (2*a) (2*d)} (hq : Path Q)
include emb ho hs hp hq

theorem one_axis (ha : 3 ≤ a) (hd : 3 ≤ d) (ind : G.Independent) (bin : Binary φ)
    (T : G.Translated φ (finrank K ((S.along Q).space a d 2 0))) :
    finrank E ((D.along P).space a d 2 1) ≤ b a d :=
  (Data.delete_any (by omega) (by omega) 2 D p S emb ho hs hp hq).trans
    (G.dimension φ ha hd ind bin T)

omit [Infinite K] in
theorem one_deletion (ha : 3 ≤ a) (hd : 3 ≤ d)
    (T : G.Translated φ (finrank K ((S.along Q).space a d 2 0)))
    {F} (split : Split φ F) (full : G.Full F) :
    (D.along P).space a d 2 1 = ⊥ := by
  have l := Data.delete_any (by omega) (by omega) 2 D p S emb ho hs hp hq
  rw [G.sparse_test φ ha hd T split full] at l
  exact Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero l)

#print axioms dimension
#print axioms sparse_test
#print axioms one_axis
#print axioms one_deletion
end
end Harborth.EvenScalar.Grid
