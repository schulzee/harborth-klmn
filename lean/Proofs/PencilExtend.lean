import PencilScalar
namespace Harborth.BasePaper.Pencil
open Harborth.Upper Harborth.TripArc Harborth.Ribbon
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {l m n a b c i j k : ℕ}
    (L : Nodes K l m n) (D : TripArc.Stars l m n)

/-- Condition I without parity constraints. The matrix coefficients lie
in the rational function field on precisely these vertices. -/
def Valid (l m n a b c : ℕ) : Prop := ∀ D, Joint (generic l m n) D a b c

variable {A B C : ℕ}

theorem transport [CharP K 2] (L' : Nodes K i j k) (D' : Stars i j k)
    (r : Mon a b c → Mon A B C) (inj : Function.Injective r)
    (p : Edge i j k → Edge l m n) (hp : ∀ e d, Meets D' e d → Meets D (p e) (p d))
    (scale : Edge i j k → K) (he : ∀ x e, ev L' (r x) e = scale e * ev L x (p e))
    (h' : Joint L' D' A B C) : Joint L D a b c := by
  rw [joint_iff] at h' ⊢
  intro f hf
  let R : Restriction K (h a b c) (h A B C) :=
    ⟨fun t => (monIdx A B C).symm (r (monIdx a b c t)),fun _ => 1⟩
  apply exterior_inj R ((monIdx A B C).symm.injective.comp (inj.comp (monIdx a b c).injective))
    (fun _ => rfl)
  apply h'
  intro e d h
  suffices atPair L' A B C (resAlt R f) e d = scale e * scale d * atPair L a b c f (p e) (p d) by
    rw [this,hf _ _ (hp e d h),mul_zero]
  rw [atPair,resAlt_eq,atPair]
  simp only [R,one_mul,row,Equiv.apply_symm_apply,he,pairing,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

open Harborth.TripArc.Drawing in
theorem Valid.extend (h : Valid i j k a b c) (x : Fin i ↪ Fin l) (y : Fin j ↪ Fin m)
    (z : Fin k ↪ Fin n) : Valid l m n a b c := by
  let L := generic l m n
  let L' : Nodes (Field3 l m n) i j k :=
    ⟨L.s ∘ x,L.t ∘ y,L.w ∘ z,L.hs.comp x.injective,L.ht.comp y.injective,L.hw.comp z.injective,
      fun _ => L.ns _,fun _ => L.nt _,fun _ => L.nw _,fun _ _ _ => L.triple _ _ _⟩
  have ind : AlgebraicIndependent (ZMod 2) (labels L') := by
    have eq : labels L' = labels L ∘ vertices x y z := by
      funext v; rcases v with _|(_|_) <;> rfl
    rw [eq]
    exact (generic_indep l m n).comp _ (vertices x y z).injective
  let := charTwo l m n
  intro D
  obtain ⟨D',hD⟩ := restrict_stars D x y z
  apply transport L D L' D' id Function.injective_id (edges x y z) hD (fun _ => 1) _
    (generic_joint L' D' ind (h D'))
  intro u e
  rw [one_mul]
  rcases e with _|(_|_) <;> rfl

#print axioms Valid.extend
end
end Harborth.BasePaper.Pencil
