import ThreeOdd47ZeroMix
namespace Harborth.ThreeOdd47.Slot.Lim
open Finset Module
open Harborth.Even47 (weight)
noncomputable section
variable {a b : ℕ} (G : B1 a b 1)

open MvPolynomial
def layer (a b m : ℕ) := span a b (fun i j s t => i < a ∧ j < m ∧ s < a ∧ t = 0)

theorem layer_dim (a b m : ℕ) : FiniteDimensional (K a b) (layer a b m) ∧
    finrank (K a b) (layer a b m) = a * (m * a) := by
  let I := Fin a × Fin m × Fin a
  let r : I → Fin 4 →₀ ℕ := fun p => expo p.1 p.2.1 p.2.2 0
  have inj : Function.Injective r := by
    rintro ⟨i,j,k⟩ ⟨x,y,z⟩ h
    have hi := DFunLike.congr_fun h 0
    have hj := DFunLike.congr_fun h 1
    have hk := DFunLike.congr_fun h 2
    simp [r,expo] at hi hj hk
    exact Prod.ext (Fin.ext hi) (Prod.ext (Fin.ext hj) (Fin.ext hk))
  let v := (basisMonomials (Fin 4) (K a b)) ∘ r
  have li := (basisMonomials (Fin 4) (K a b)).linearIndependent.comp r inj
  have eq : layer a b m = Submodule.span (K a b) (Set.range v) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i,j,k,l,⟨hi,hj,hk,rfl⟩,rfl⟩
      apply Submodule.subset_span
      exact ⟨(⟨i,hi⟩,⟨j,hj⟩,⟨k,hk⟩),by simp [v,r,coe_basisMonomials,mono_eq]⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨i,j,k⟩,rfl⟩
      simp only [v,r,Function.comp_apply,coe_basisMonomials,← mono_eq]
      exact mono_mem ⟨i.isLt,j.isLt,k.isLt,rfl⟩
  rw [eq]
  exact ⟨Module.Finite.span_of_finite _ (Set.finite_range v), (finrank_span_eq_card li).trans (by simp [I])⟩

instance finiteSmall (a b : ℕ) : FiniteDimensional (K a b) (smallA a b) :=
  (layer_dim a b b).1

theorem broad_eq (a b : ℕ) : broad a b = layer a b (b+1) := by
  unfold broad layer
  simp

instance finiteBroad (a b : ℕ) : FiniteDimensional (K a b) (broad a b) := by
  rw [broad_eq]
  exact (layer_dim a b _).1

#print axioms layer_dim
end
end Harborth.ThreeOdd47.Slot.Lim
