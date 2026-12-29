import PencilMate

namespace Harborth.BasePaper.Pencil
open Harborth.Upper
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {l m n a b c A B C w : ℕ}
    (L : Nodes K l m n) (D : TripArc.Stars l m n)

/-- The opposite-pair clause in the even-degree star lemma, at an A vertex. -/
def LocalPairs (c C p : ℕ) (i : Fin l) : Prop :=
  ∃ M : Fin m ⊕ Fin n → Fin m ⊕ Fin n, Function.Involutive M ∧ (∀ r, r ≠ M r) ∧
    ∀ z : Tensor K p, (∀ f, starBilin L D c C p p (.inl i) z f = 0) →
      ∀ r, μ L (starA i r) * value z (nodeA L i r) (nodeA L i r) =
        μ L (starA i (M r)) * value z (nodeA L i (M r)) (nodeA L i (M r))

lemma diag_A (i : Fin l) (z : Tensor K (h A B C)) (r : Fin m ⊕ Fin n) :
    weighted (Xmat L A B C) (weight L) z ((edgeIdx l m n).symm (starA i r)) =
      μ L (starA i r) * value (push (restrict L A B C (.inl i)) z) (nodeA L i r) (nodeA L i r) := by
  have he : incident (.inl i) (starA i r) := by
    cases r
    · exact .inl rfl
    · exact .inr rfl
  have eq : arg L (.inl i) (starA i r) = nodeA L i r := by cases r <;> rfl
  rw [diag_eval,Equiv.apply_symm_apply,restrict_pair L _ z he he,eq]
  simp [rho]

variable [CharP K 2] [Infinite K]

theorem dataB
    (L : Nodes K (2*a+1) (2*(b+1)) (2*(c+1)))
    (D : TripArc.Stars (2*a+1) (2*(b+1)) (2*(c+1))) (hw : D.cr ≤ w)
    (kp : Joint L D a b (c+1)) (kq : Joint L D a (b+1) c)
    (hs : ∀ v, LocalSym L D (c+1) c (cap a b (c+1) v) (cap a (b+1) c v) v)
    (ho : ∀ j, LocalOdd L D (c+1) c (a+c+1) (.inr (.inl j)))
    (hp : ∀ i, LocalPairs L D (c+1) c (b+1+c+1) i) :
    ∃ W : BData K a b c w, Nonempty (Opposite W.diag ((2*a+1)*(c+1))) := by
  let W := witness L D (a:=a) (b:=b) (c:=c+1) (A:=a) (B:=b+1) (C:=c)
    (by omega) (by omega) (by omega) kp kq (star_kernel L D hs)
  choose M hi hf hm using hp
  refine ⟨W.pad hw,⟨opposite _ rfl M hi hf ?_ ?_⟩⟩
  · rintro ⟨_,z,hz,rfl⟩ j e he
    have hy : Ymap L D a b (c+1) a (b+1) c z = 0 := ((W.pad hw).bzero hz).1
    change weighted (Xmat L a (b+1) c) (weight L) z ((edgeIdx _ _ _).symm e) = 0
    rw [diag_eval,Equiv.apply_symm_apply,odd_edge L D (a:=a) (b:=b) (c:=c+1)
      (.inr (.inl j)) rfl (ho j) z hy e he,mul_zero]
  · rintro ⟨_,z,hz,rfl⟩ i p
    have hy : Ymap L D a b (c+1) a (b+1) c z = 0 := ((W.pad hw).bzero hz).1
    have test := star_test L D (.inl i) z hy
    rw [show cap a b (c+1) (.inl i : V (2*a+1) (2*(b+1)) (2*(c+1))) = b+1+c+1 by
      simp [cap]; omega] at test
    exact (diag_A L i z p).trans ((hm i _ test p).trans (diag_A L i z _).symm)

#print axioms dataB
end
end Harborth.BasePaper.Pencil
