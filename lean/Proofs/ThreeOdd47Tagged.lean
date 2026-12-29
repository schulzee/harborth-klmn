import ThreeOdd47TaggedLayer

/-! R96 Lemma 7.2. Assemble the independent families and choose presentations. -/
namespace Harborth.ThreeOdd47.Slot.Lim
open Module Tagged
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {A B : Submodule (K a b) (Poly a b)}

theorem tagged (F : PosFamilies G) (z : ZeroSpaces G A B)
    (gen : ∀ {S T}, GenA G A S → GenB G B T →
      Lift G ⟨S,T⟩ ∧ M G (wz * S.r 0 * T.r 0) = 0) :
    ∃ W, Nonempty (RawSpace G W) := by
  obtain ⟨f,li,mem⟩ := stages F z (min a b)
  let W := Submodule.span (K a b) (Set.range f)
  have inc : W ≤ allGen G A B := Submodule.span_le.mpr (by
    rintro _ ⟨i,rfl⟩
    exact (mem i).1)
  have rep (x : W) : ∃ S T, GenA G A S ∧ GenB G B T ∧ x.val = S.r 0 + rev (T.r 0) :=
    inc x.property
  choose S T h k r using rep
  refine ⟨W,⟨⟨?_,?_,fun i => ⟨S i,T i⟩,fun i => (gen (h i) (k i)).1,
    r,fun i j => (gen (h i) (k j)).2⟩⟩⟩
  · unfold W price
    rw [finrank_span_eq_card li,Fintype.card_fin]
    push_cast
    have := z.size
    omega
  · unfold W
    exact FiniteDimensional.span_of_finite _ (Set.finite_range f)

#print axioms tagged
end
end Harborth.ThreeOdd47.Slot.Lim
