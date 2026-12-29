import BaseRank
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Eigenspace.Basic

namespace Harborth.BasePaper
open Module Module.End LinearMap

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

/-- An adjacent face has the same eigenvalues: update in the direction
of a common eigenvector, leaving that vector unchanged. No determinant
calculation or assumption of diagonalizability is needed. -/
theorem jump {A B : Module.End K V} {a b : K} {x : V}
    (ne : x ≠ 0) (ax : A x = a • x) (bx : B x = a • x)
    (line : ∀ y, ∃ t : K, B y = A y + t • x) (ev : A.HasEigenvalue b) :
    B.HasEigenvalue b := by
  by_cases e : a = b
  · subst b
    exact hasEigenvalue_of_hasEigenvector (x := x) ⟨mem_eigenspace_iff.mpr bx, ne⟩
  obtain ⟨y,hy,ny⟩ := ev.exists_hasEigenvector
  have ay := mem_eigenspace_iff.mp hy
  obtain ⟨t,by'⟩ := line y
  let z := (a-b) • y - t • x
  apply hasEigenvalue_of_hasEigenvector (x := z)
  constructor
  · apply mem_eigenspace_iff.mpr
    unfold z
    rw [map_sub, map_smul, map_smul, bx, by', ay]
    module
  · intro h
    have eq : (a-b) • y = t • x := sub_eq_zero.mp h
    have eqA := congrArg A eq
    rw [map_smul, map_smul, ax, ay, smul_comm t a, ← eq, smul_comm (a-b) b] at eqA
    have zero : (a-b) • ((a-b) • y) = 0 := by rw [sub_smul a b ((a-b) • y), eqA, sub_self]
    exact smul_ne_zero (sub_ne_zero.mpr e) (smul_ne_zero (sub_ne_zero.mpr e) ny) zero

variable {E F : Type} [Fintype E] [Infinite K] [FiniteDimensional K V]

/-- Over an infinite field, a single vector separates all pairs of
coordinate projections that differ on the subspace. -/
theorem separates (W : Submodule K (E → K)) :
    ∃ v : W, ∀ i j : E, v.val i = v.val j → ∀ u : W, u.val i = u.val j := by
  let I := {ij : E × E // ∃ u : W, u.val ij.1 ≠ u.val ij.2}
  let f : I → Dual K W := fun ij =>
    ((LinearMap.proj (R := K) (φ := fun _ : E => K) ij.val.1 - LinearMap.proj (R := K) (φ := fun _ : E => K) ij.val.2) : (E → K) →ₗ[K] K).comp W.subtype
  have nz (i : I) : ∃ u, f i u ≠ 0 := by
    obtain ⟨u,hu⟩ := i.property
    exact ⟨u, sub_ne_zero.mpr hu⟩
  obtain ⟨v,hv⟩ := Dual.exists_forall_ne_zero_of_forall_exists f nz
  refine ⟨v, fun i j e u => ?_⟩
  by_contra bad
  exact hv ⟨(i,j),u,bad⟩ (sub_eq_zero.mpr e)

/-- A family of edge values that is the spectrum of one finite-dimensional
operator (allowed to vary with the vector) has bounded dimension. -/
theorem spectralDim (W : Submodule K (E → K))
    (h : ∀ v : W, ∃ A : Module.End K V, ∀ i, A.HasEigenvalue (v.val i)) :
    finrank K W ≤ finrank K V := by
  classical
  obtain ⟨v,hv⟩ := separates W
  obtain ⟨A,hA⟩ := h v
  let S := Set.range v.val
  let rep : S → E := fun t => Classical.choose t.property
  have spec (t : S) : v.val (rep t) = t.val := Classical.choose_spec t.property
  let g := (LinearMap.funLeft K K rep).comp W.subtype
  have inj : Function.Injective g := by
    intro u w eq
    apply Subtype.ext
    funext i
    let t : S := ⟨v.val i,i,rfl⟩
    rw [← hv (rep t) i (spec t) u, ← hv (rep t) i (spec t) w]
    exact congrFun eq t
  have lower := LinearMap.finrank_le_finrank_of_injective inj
  rw [finrank_pi] at lower
  have eigen (t : S) : ∃ x, A.HasEigenvector t.val x := by
    rw [← spec t]
    exact (hA _).exists_hasEigenvector
  choose x hx using eigen
  exact lower.trans (A.eigenvectors_linearIndependent S x hx).fintype_card_le_finrank

/-- Local part of the face argument: the dual graph is connected, labels
are nonzero, and both incident faces have the prescribed eigenpair. -/
structure FaceData (V : Type) [AddCommGroup V] [Module K V] (F : Type) (v : E → K) where
  root : F
  face : F → Module.End K V
  label : E → V
  nonzero : ∀ i, label i ≠ 0
  side : E → F
  eigen : ∀ i, face (side i) (label i) = v i • label i
  adj : F → F → Prop
  connected : ∀ f, Relation.ReflTransGen adj f root
  step : ∀ f g, adj f g → ∃ i, face f (label i) = v i • label i ∧
    face g (label i) = v i • label i ∧ ∀ y, ∃ t : K, face g y = face f y + t • label i

theorem faceDim (W : Submodule K (E → K))
    (data : ∀ v : W, FaceData V F v.val) : finrank K W ≤ finrank K V := by
  apply spectralDim
  intro v
  let D := data v
  refine ⟨D.face D.root, fun i => ?_⟩
  have propagate {f g} (p : Relation.ReflTransGen D.adj f g)
      (ev : (D.face f).HasEigenvalue (v.val i)) : (D.face g).HasEigenvalue (v.val i) := by
    induction p with
    | refl => exact ev
    | tail _ edge ih =>
      obtain ⟨j,hj,hk,hline⟩ := D.step _ _ edge
      exact jump (D.nonzero j) hj hk hline ih
  exact propagate (D.connected (D.side i))
    (hasEigenvalue_of_hasEigenvector (x := D.label i)
      ⟨mem_eigenspace_iff.mpr (D.eigen i), D.nonzero i⟩)

#print axioms faceDim
end Harborth.BasePaper
