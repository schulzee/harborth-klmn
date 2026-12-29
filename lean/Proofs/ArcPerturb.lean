import UpperSweep

/-! Simultaneous perturbation of all vertices of a finite polygonal subdivision. -/
namespace Harborth.Arc
open Harborth.Upper

theorem perturb {I : Type} [Fintype I] (p : I → Point) {ε : ℝ} (h : 0 < ε) :
    ∃ q : I → Point, (∀ i, dist (q i) (p i) < ε) ∧ Function.Injective (fun i => (q i).1) ∧
      ∀ i j k, i ≠ j → i ≠ k → j ≠ k → det (q i) (q j) (q k) ≠ 0 := by
  classical
  let l := Fintype.card I
  let e := Fintype.equivFin I
  let a : I → V l 0 0 := fun i => .inl (e i)
  have ai : Function.Injective a := fun _ _ he => e.injective (Sum.inl.inj he)
  let f : Place l 0 0 := Sum.elim (p ∘ e.symm) (fun _ => (0,0))
  let U : Set (Place l 0 0) := ⋂ i, {g | dist (g (a i)) (p i) < ε}
  have ho : IsOpen U := isOpen_iInter_of_finite fun i =>
    isOpen_lt ((continuous_apply (a i)).dist continuous_const) continuous_const
  have hf : f ∈ U := Set.mem_iInter.mpr fun i => by simpa [f,a] using h
  obtain ⟨ox,dx⟩ := distinct_abscissae l 0 0
  obtain ⟨g,⟨hg,hx⟩,gen⟩ := (dense_general l 0 0).inter_open_nonempty _ (ho.inter ox)
    (dx.inter_open_nonempty _ ho ⟨f,hf⟩)
  refine ⟨g ∘ a, fun i => Set.mem_iInter.mp hg i, fun _ _ he => ai ((show Function.Injective (fun i => (g i).1) from hx) he), ?_⟩
  intro i j k ij ik jk
  let t : Fin 3 → V l 0 0 := ![a i, a j, a k]
  have inj : Function.Injective t := by
    have h₁ := ai.ne ij
    have h₂ := ai.ne ik
    have h₃ := ai.ne jk
    intro x y he
    fin_cases x <;> fin_cases y <;>
      first | rfl | exact (h₁ he).elim | exact (h₁ he.symm).elim | exact (h₂ he).elim | exact (h₂ he.symm).elim | exact (h₃ he).elim | exact (h₃ he.symm).elim
  exact (show General g from gen).1 ⟨t,inj⟩

#print axioms perturb
end Harborth.Arc
