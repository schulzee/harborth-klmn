import AllEvenThreeAxisReduction
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal

namespace Harborth.Two
open Harborth.MainConjecture Module

/-- Exponent grid in shifted coordinates for the balanced pair of degree caps. Zero means the constant coefficient. -/
abbrev Grid (m : ℕ) := Fin (m/2+1) × Fin ((m-1)/2+1)
abbrev Boundary (m : ℕ) := Fin ((m-1)/2+1) ⊕ Fin (m/2)

def edge {m : ℕ} : Boundary m → Grid m
  | .inl j => (0,j)
  | .inr i => (i.succ,0)

theorem edge_inj (m : ℕ) : Function.Injective (@edge m) := by
  intro i j
  cases i <;> cases j <;> simp [edge, Ne.symm (Fin.succ_ne_zero _)]

theorem edge_iff {m : ℕ} (p : Grid m) :
    p ∈ Set.range (@edge m) ↔ p.1 = 0 ∨ p.2 = 0 := by
  constructor
  · rintro ⟨i,rfl⟩
    cases i <;> simp [edge]
  · obtain ⟨i,j⟩ := p
    change i = 0 ∨ j = 0 → _
    rintro (rfl | rfl)
    · exact ⟨.inl j,rfl⟩
    · cases i using Fin.cases with
      | zero => exact ⟨.inl 0,rfl⟩
      | succ i => exact ⟨.inr i,rfl⟩

theorem grid_card (m : ℕ) (hm : 0 < m) : Fintype.card (Grid m) = z (m+2) := by
  simp only [Grid, Fintype.card_prod, Fintype.card_fin, z]
  congr 1 <;> omega

theorem boundary_card (m : ℕ) (hm : 0 < m) : Fintype.card (Boundary m) = m := by
  simp only [Boundary, Fintype.card_sum, Fintype.card_fin]
  omega

variable (K : Type) [Field K] (m n : ℕ)

/-- In shifted coordinates the forbidden block is the product of both boundaries. -/
def restrictBlock := LinearMap.funLeft K K (Prod.map (@edge m) (@edge n))
abbrev Space := LinearMap.ker (restrictBlock K m n)

theorem dimension (hm : 0 < m) (hn : 0 < n) : finrank K (Space K m n) = H 2 m n := by
  have onto : Function.Surjective (restrictBlock K m n) :=
    LinearMap.funLeft_surjective_of_injective K K _ (Function.Injective.prodMap (edge_inj m) (edge_inj n))
  have eq := (restrictBlock K m n).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, finrank_pi, finrank_pi,
    Fintype.card_prod, Fintype.card_prod, boundary_card m hm, boundary_card n hn,
    grid_card m hm, grid_card n hn] at eq
  unfold Space
  have ar := (dimS_two_eq_H_nat m n).1
  unfold Z at ar
  omega

/-- Ordered crossing coordinates, two per crossing. -/
abbrev Coordinates (K : Type) (c : ℕ) := (Fin c → K) × (Fin c → K)

theorem lower (hm : 0 < m) (hn : 0 < n) {c : ℕ}
    (ev : Space K m n →ₗ[K] Coordinates K c) (inj : Function.Injective ev)
    (form : LinearMap.BilinForm K (Coordinates K c)) (nd : form.Nondegenerate)
    (iso : ∀ x y, form (ev x) (ev y) = 0) : H 2 m n ≤ c := by
  have sub : ev.range ≤ form.orthogonal ev.range := by
    rintro _ ⟨y,rfl⟩
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    rintro _ ⟨x,rfl⟩
    exact iso x y
  have bound := Submodule.finrank_mono sub
  rw [LinearMap.BilinForm.finrank_orthogonal nd, LinearMap.finrank_range_of_inj inj,
    dimension K m n hm hn, finrank_prod, finrank_pi, Fintype.card_fin] at bound
  omega

#print axioms dimension
#print axioms lower

/-- Use X=x-s₂, Y=y-s₁, U=u+t₁, V=v+t₂. On X=0 or Y=0, the
    remaining polynomial must be a multiple of U V. This is the coefficient
    test: no surviving monomial may have U- or V-exponent zero. -/
theorem slices (p : Grid m × Grid n → K) :
    p ∈ Space K m n ↔ ∀ i j, (i.1 = 0 ∨ i.2 = 0) → (j.1 = 0 ∨ j.2 = 0) →
      p (i,j) = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h i j hi hj
    obtain ⟨a,rfl⟩ := (edge_iff i).mpr hi
    obtain ⟨b,rfl⟩ := (edge_iff j).mpr hj
    exact congrFun h (a,b)
  · intro h
    funext w
    exact h _ _ ((edge_iff _).mp ⟨w.1,rfl⟩) ((edge_iff _).mp ⟨w.2,rfl⟩)

variable {K} {c : ℕ}

def cross (w : Fin c → K) (x y : Coordinates K c) :=
  ∑ i, w i * (x.1 i * y.2 i + x.2 i * y.1 i)

def pairing (w : Fin c → K) : LinearMap.BilinForm K (Coordinates K c) :=
  LinearMap.mk₂ K (cross w)
    (by intros; simp [cross, ← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intros; ring)
    (by intros; simp [cross, Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring)
    (by intros; simp [cross, ← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intros; ring)
    (by intros; simp [cross, Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring)

theorem perfect (w : Fin c → K) (hw : ∀ i, w i ≠ 0) : (pairing w).Nondegenerate := by
  rw [LinearMap.BilinForm.nondegenerate_iff_ker_eq_bot, LinearMap.ker_eq_bot']
  intro x h
  have zero (y : Coordinates K c) : cross w x y = 0 := LinearMap.congr_fun h y
  apply Prod.ext
  · funext i
    have e := zero (0, fun j => if j = i then 1 else 0)
    simpa [cross, mul_ite, hw] using e
  · funext i
    have e := zero (fun j => if j = i then 1 else 0, 0)
    simpa [cross, mul_ite, hw] using e

theorem crossingBound (hm : 0 < m) (hn : 0 < n) (w : Fin c → K) (hw : ∀ i, w i ≠ 0)
    (ev : Space K m n →ₗ[K] Coordinates K c) (inj : Function.Injective ev)
    (iso : ∀ x y, cross w (ev x) (ev y) = 0) : H 2 m n ≤ c :=
  lower K m n hm hn ev inj (pairing w) (perfect w hw) iso

#print axioms slices
#print axioms crossingBound
end Harborth.Two
