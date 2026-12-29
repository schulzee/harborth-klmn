import Public
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! A direct dimension argument for the master bound in §3 of the base paper.
Use the primal space of restrictions and crossing evaluations together, with
the corresponding dual functional on both summands. This keeps the diagonal
error on the *joint* kernel, which suffices even for the all-odd case. -/
namespace Harborth.BasePaper
open Module LinearMap

variable {K P Q T Z D : Type} [Field K]
  [AddCommGroup P] [Module K P] [FiniteDimensional K P]
  [AddCommGroup Q] [Module K Q] [FiniteDimensional K Q]
  [AddCommGroup T] [Module K T] [FiniteDimensional K T]
  [AddCommGroup Z] [Module K Z] [FiniteDimensional K Z]
  [AddCommGroup D] [Module K D]

theorem restrict_rank (f : T →ₗ[K] D) (W : Submodule K T) :
    finrank K (W.map f) + finrank K (W ⊓ ker f : Submodule K T) = finrank K W := by
  have h := (f.domRestrict W).finrank_range_add_finrank_ker
  rw [range_domRestrict, ← Submodule.finrank_map_subtype_eq W, ker_domRestrict,
    Submodule.map_comap_eq, Submodule.range_subtype] at h
  exact h

/-- A=(R_P,X_P), B=(Y,-weighted X_Q J), J=symmetrization, α=weighted diagonal.
N is the joint kernel of R_Q,X_Q. The local implication is only needed on
ker B ∩ ker α. Bounds on both joint kernels allow the quantitative version. -/
theorem master
    (A : P →ₗ[K] Z) (B : T →ₗ[K] Dual K Z) (J : T →ₗ[K] Q) (α : T →ₗ[K] D)
    (N : Submodule K Q) (h L : ℕ)
    (pair : ∀ p t, B t (A p) = 0)
    (surj : Function.Surjective J)
    (squares : h ≤ finrank K ((ker J).map α))
    (localZero : ∀ t, B t = 0 → α t = 0 → J t ∈ N)
    (diag : finrank K ((ker B).map α) ≤ L) :
    finrank K P + finrank K Q + h ≤
      finrank K Z + L + finrank K (ker A) + finrank K N := by
  have orth : range B ≤ (range A).dualAnnihilator := by
    rintro _ ⟨t,rfl⟩
    apply Submodule.mem_dualAnnihilator _ |>.mpr
    rintro _ ⟨p,rfl⟩
    exact pair p t
  have orthDim := Submodule.finrank_mono orth
  have Zdim := Subspace.finrank_add_finrank_dualAnnihilator_eq (range A)
  have Adim := A.finrank_range_add_finrank_ker
  have Bdim := B.finrank_range_add_finrank_ker
  have Jdim := J.finrank_range_add_finrank_ker
  rw [range_eq_top.mpr surj, finrank_top] at Jdim
  have sq := restrict_rank α (ker J)
  have dg := restrict_rank α (ker B)
  let W : Submodule K T := ker B ⊓ ker α
  have res := restrict_rank J W
  have im : W.map J ≤ N := by
    rintro _ ⟨t,ht,rfl⟩
    exact localZero t ht.1 ht.2
  have sub : W ⊓ ker J ≤ ker J ⊓ ker α := fun _ ht => ⟨ht.2,ht.1.2⟩
  have imDim := Submodule.finrank_mono im
  have subDim := Submodule.finrank_mono sub
  change finrank K ((ker B).map α) + finrank K W = _ at dg
  omega

#print axioms master
end Harborth.BasePaper
