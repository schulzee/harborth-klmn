import EvenScalarSpace
namespace Harborth.EvenScalar.Grid
open Harborth.EvenStage
noncomputable section
variable {K : Type} [Field K] {a d : ℕ}
variable (D : Data K (2*a) (2*d)) (r : Fin (2*a)) (t : Fin (2*d))

instance finite_space : Module.Finite K (space D r t) := by
  let L : space D r t →ₗ[K] (Fin (d+2) × Fin (a+2) × Fin (d+2) × Fin (a+2) → K) :=
    { toFun := fun J i => J.val i.1 i.2.1 i.2.2.1 i.2.2.2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply Module.Finite.of_injective L
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro J eq
  apply Subtype.ext
  funext f e g h
  change J.val f e g h = 0
  by_contra nz
  have s : Solution D r t J.val := J.property
  have := (s.support f e g h nz).1
  unfold caps at this
  exact nz (congrFun eq (⟨f,by omega⟩,⟨e,by omega⟩,⟨g,by omega⟩,⟨h,by omega⟩))

#print axioms finite_space
end
end Harborth.EvenScalar.Grid
