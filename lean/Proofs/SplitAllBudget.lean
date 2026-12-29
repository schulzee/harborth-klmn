import SplitAllRegular
import SplitAllCenters
namespace Harborth.SplitAll.Trace
open Harborth.EvenStage.OrderOne.Shift Module Polynomial LinearMap Matrix Finset
noncomputable section
variable {K H J U V E : Type} [Field K] [Fintype J] [Fintype H] [Fintype U] [Fintype V] {q : ℕ}
set_option maxHeartbeats 2200000

abbrev Visible (q : ℕ) (U V : Type) := Fin q × (U ⊕ V)

def prices (q s : ℕ) : H ⊕ Visible q U V → ℕ :=
  Sum.elim (fun _ => s) (fun z => Sum.elim (fun _ => s) (fun _ => q-1) z.2)

def depth (q s : ℕ) (H U V : Type) [Fintype H] [Fintype U] [Fintype V] :=
  (Fintype.card H + q * Fintype.card U) * s + q * Fintype.card V * (q-1)

theorem price (s : ℕ) : (∑ i : H ⊕ Visible q U V, prices q s i) = depth q s H U V := by
  simp [Visible,depth,prices,Fintype.sum_sum_type,Fintype.sum_prod_type]
  ring

/-- Theorem 5 in matrix form. B is the eliminated block, A contains the visible
columns, and E₀ consists of the evaluation equations which descend to the projection. -/
theorem budget (s : ℕ) (x : Fin q → K) (hx : Function.Injective x)
    (B : Matrix J H K[X]) (A : Matrix J (Visible q U V) K[X])
    (bd : ∀ j i, (fromCols B A j i).natDegree ≤ prices q s i)
    (E₀ : Matrix E (Visible q U V) K[X])
    (descends : ∀ y z, B.map inc *ᵥ z + A.map inc *ᵥ y = 0 → y ∈ solutions E₀)
    (M N : Fin q → (U → K) →ₗ[K] (V → K))
    (rows : ∀ z, reduced E₀ z = 0 → ∀ i,
      center Sum.inr (x i) z = M i (center Sum.inl (x i) z) ∧
      center Sum.inr (x i) z = N i (center Sum.inl (x i) z)) :
    ∃ (F : Matrix J (Visible q U V) K[X]) (T : Fin q → Submodule K (U → K)),
      (∀ y, y ∈ solutions F ↔ ∃ z, B.map inc *ᵥ z + A.map inc *ᵥ y = 0) ∧
      (∀ i y, y ∈ T i ↔ ∃ z, finiteTest F (depth q s H U V) z ∧
        (∀ h : Fin q, h.val < i.val → center Sum.inl (x h) z = 0) ∧
        center Sum.inl (x i) z = y) ∧
      (∀ i, T i ≤ LinearMap.ker (M i - N i)) ∧
      finrank (Fr K) (solutions F) = ∑ i, finrank K (T i) := by
  obtain ⟨F,proj,prec⟩ := projected_test B A _ bd
  rw [price] at prec
  let S := red (solutions F)
  let X₀ := fun i : Fin q => center (Sum.inl : U → U ⊕ V) (q := q) (x i)
  have evals (z) (hz : z ∈ S) : reduced E₀ z = 0 := by
    apply reduce_eq
    obtain ⟨f,h,e⟩ := hz
    obtain ⟨g,eq⟩ := (proj _).mp h
    exact ⟨f,descends _ g eq,e⟩
  have inj : ∀ z ∈ S, (∀ i, X₀ i z = 0) → z = 0 := by
    intro z h hz
    have hp : ∀ i, center Sum.inr (x i) z = 0 := by
      intro i
      change ∀ i, center Sum.inl (x i) z = 0 at hz
      rw [(rows z (evals z h) i).1,hz i,map_zero]
    funext ⟨j,u⟩
    cases u with
    | inl u => exact center_zero Sum.inl x hx z hz j u
    | inr v => exact center_zero Sum.inr x hx z hp j v
  refine ⟨F,traceAt S X₀,proj,?_,?_,(rank_red _).symm.trans (trace_sum S X₀ inj)⟩
  · intro i y
    simp_rw [prec]
    exact ⟨fun ⟨z,⟨h,e⟩,g⟩ => ⟨z,h,e,g⟩,fun ⟨z,h,e,g⟩ => ⟨z,⟨h,e⟩,g⟩⟩
  rintro i y ⟨z,⟨h,_⟩,rfl⟩
  obtain ⟨h₁,h₂⟩ := rows z (evals z h) i
  exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h₁.symm.trans h₂))
#print axioms budget
end
end Harborth.SplitAll.Trace
