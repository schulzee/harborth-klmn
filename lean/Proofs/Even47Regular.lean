import Even47Rank
import SplitAllReduction

/-! Lemma 3.3, regular basis. Lift a basis of the reduction to polynomial
vectors. The subspace they span has the same reduction and hence full dimension. -/
namespace Harborth.Even47
open Harborth.SplitAll.Trace Harborth.EvenStage.OrderOne.Shift Module Polynomial
noncomputable section
variable {k I : Type} [Field k] [Fintype I]

theorem regular_basis (S : Submodule (Fr k) (I → Fr k)) :
    ∃ f : Fin (finrank (Fr k) S) → I → k[X],
      Submodule.span (Fr k) (Set.range fun j i => inc (f j i)) = S ∧
      LinearIndependent (Fr k) (fun j i => inc (f j i)) ∧
      LinearIndependent k (fun j i => (f j i).coeff 0) ∧
      Submodule.span k (Set.range fun j i => (f j i).coeff 0) = red S := by
  let b := (finBasis k (red S)).reindex (finCongr (rank_red S))
  let v := fun j => (b j : I → k)
  have hi : LinearIndependent k v :=
    b.linearIndependent.map' (red S).subtype (Submodule.ker_subtype _)
  have hs : Submodule.span k (Set.range v) = red S := by
    change Submodule.span k (Set.range ((red S).subtype ∘ b)) = _
    rw [Set.range_comp, ← Submodule.map_span, b.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  choose f hf hc using fun j => (show ∃ p : I → k[X],
    (fun i => inc (p i)) ∈ S ∧ ∀ i, (p i).coeff 0 = v j i from (b j).property)
  let W := Submodule.span (Fr k) (Set.range fun j i => inc (f j i))
  have sub : W ≤ S := Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact hf j)
  have lift : red S ≤ red W := by
    rw [← hs]
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact ⟨f j,Submodule.subset_span ⟨j,rfl⟩,hc j⟩
  have eq : W = S := Submodule.eq_of_le_of_finrank_le sub (by
    rw [← rank_red S, ← rank_red W]
    exact Submodule.finrank_mono lift)
  refine ⟨f,eq,?_,?_,?_⟩
  · rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin]
    change finrank (Fr k) S = finrank (Fr k) W
    rw [eq]
  · simpa only [hc] using hi
  · simpa only [hc] using hs

#print axioms regular_basis
end
end Harborth.Even47
