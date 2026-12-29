import TripEightEight

namespace Harborth.BasePaper.Spoke
open Pencil Harborth.ParallelSmallOdd Coupled
variable {a d h L : ℕ}

/-- At the extremal row order, the residual y-degree is zero. The
2a+1 horizontal nodes and one vertical node then exceed the r-cap
whenever the two half-sizes differ by at most one in this direction. -/
theorem Witness.top (w : Witness a d h L) (e : a = L+1) : a+2 ≤ d := by
  by_contra! small
  obtain ⟨_,_,_,hd,_⟩ := w.bounds
  obtain ⟨D,F,m,n,sy,z,van,data⟩ := w
  let := charTwo (2*a+1) (2*d) (2*h+1)
  let G := grid a d h
  have ht : ∀ j, G.t j ≠ 0 := (generic _ _ _).nt
  obtain ⟨r,i,j,ne⟩ := data.ne
  apply ne
  rw [← Highest.form_eq _ data.sum_high _ _ _ _ (ht j) (sum_ne G i j)]
  let u : Fin (2*a+1) ⊕ Unit → Base a d h := Sum.elim G.s (fun _ => G.t j)
  have inj : Function.Injective u := by
    rintro (x|x) (y|y) he
    · exact congrArg Sum.inl (G.hs he)
    · exact (G.diff x j he).elim
    · exact (G.diff y j (Eq.symm he)).elim
    · exact congrArg Sum.inr (Subsingleton.elim _ _)
  apply (Highest.degree_r _ L _ _).zero inj (by simp; omega)
  rintro (x|_)
  · apply (Highest.degree_y _ data.sum_high _ _ _).zero
      (v:=fun _ : Unit => G.s x) (Function.injective_of_subsingleton _) (by simp; omega)
    exact fun _ => data.horizontal ht (by omega) x _
  · exact data.vertical ht j _

theorem nine_no_cubic (hd : d ≤ 5) : ¬ Witness 4 d h 3 :=
  fun w => by have := w.top rfl; omega

#print axioms Witness.top
#print axioms nine_no_cubic
end Harborth.BasePaper.Spoke
