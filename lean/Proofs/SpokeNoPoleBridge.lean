import SpokeTensorTrace
import SpokeNoPoleBoundary
import SpokeNoPoleColumn
import SpokeNoPoleIndependence
import SpokeStrictLeading

namespace Harborth.BasePaper.Spoke.NoPole
open Harborth.ParallelSmallOdd Finset Pencil Coupled
noncomputable section
variable {K : Type} [Field K] {a d h m n : ℕ}
  (G : Grid K (2*a+1) (2*d)) (D : TripArc.Stars (2*a+1) (2*d) (2*h+1))
  (A : MatrixU K a d h)

theorem convert_ne [Infinite K] (ne : ∃ p q, A p q ≠ 0)
    (support : ∀ p q, A p q ≠ 0 → h ≤ p.k ∧ h ≤ q.k) :
    convertTensor A ≠ 0 := by
  intro zero
  have e : A = 0 := by
    apply tensor_independent A support
    intro x y u v
    rw [← convert_pol,zero]
    simp [sample]
  obtain ⟨p,q,neq⟩ := ne
  exact neq (by rw [e]; rfl)

/-- The horizontal tree identities in the monomial basis. -/
def Tree (T : Tensor K a d) : Prop :=
  ∀ (i₀ : Fin (2*a+1)) (j₀ : Fin (2*d)) (α γ : Fin a),
    ∑ j : Cell a d, ∑ i : Cell a d,
      fill i₀ j₀ (fun r => (den G.w r)⁻¹ * G.w r ^ α.val *
        ev _ (G.w r) (G.s j.1) (sample T (G.w r) (G.t j.2))) i *
      G.base j.1 j.2 * G.s j.1 ^ γ.val * D.matrix K (.inl i) (.inl j) = 0

def Reduction : Prop :=
  ∀ T : Tensor K a d, T ≠ 0 → (∀ x y, ev _ x y (sample T x y) = 0) →
    Zeros G.s D G.t T → Tree G D T →
      ∃ V : Tensor K a d, V ≠ 0 ∧ V (Fin.last d) (Fin.last d) = 0 ∧
        Zeros G.s D (fun j => (G.t j)⁻¹) V ∧ ∀ k, Survives G.s D (fun j => (G.t j)⁻¹) V k

variable [CharP K 2] [Infinite K]
theorem unsupported (ha : 0 < a) (hd : 0 < d) (nz : ∀ r, G.w r ≠ 0)
    (red : Reduction G D)
    (ne : ∃ p q, A p q ≠ 0)
    (strict : ∀ p q, A p q ≠ 0 → 2*h < p.k+q.k)
    (zero : ∀ i j, Meets D (.inl i) (.inl j) →
      ∑ p, ∑ q, A p q * gg p (G.t i.2) (G.s i.1) * gg q (G.t j.2) (G.s j.1) = 0)
    (terminal : Terminal G D A 0)
    (support : ∀ p q, A p q ≠ 0 → h ≤ p.k ∧ h ≤ q.k) : False := by
  have zs : Zeros G.s D G.t (convertTensor A) := by
    intro i j r t e
    have nt (k) : G.t k ≠ 0 := nz (.inr k)
    rw [convert_grid A support (nt i) (sum_ne G r i) (nt j) (sum_ne G t j)]
    exact zero (r,i) (t,j) e
  have tr := convert_both A support strict
  have bd : Tree G D (convertTensor A) := boundary G D A _ hd nz terminal
    (fun r _ _ _ nx ny => convert_trace A support r nx ny)
  obtain ⟨V,v,c,z,b⟩ := red _ (convert_ne A ne support) tr zs bd
  exact v (column_zero G.s D (fun j => (G.t j)⁻¹) G.hs rfl ha
    (fun i j e => G.ht (inv_injective e)) hd ⟨0,by omega⟩ V c z (b _))

#print axioms unsupported
end
end Harborth.BasePaper.Spoke.NoPole
