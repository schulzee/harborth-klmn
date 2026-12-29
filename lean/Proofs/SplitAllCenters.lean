import SplitAllNullity
import SplitAllFlips

/-! Card 142, §5.3. The finite tests at distinct centers in a polynomial system. -/
namespace Harborth.SplitAll.Trace
open Harborth.EvenStage.OrderOne.Shift Harborth.EvenStage.BundleAll Module Polynomial LinearMap Matrix Finset
noncomputable section
variable {K I J U V : Type} [Field K] [Fintype J] {q : ℕ}
set_option maxHeartbeats 1600000

def center (e : U → I) (x : K) : (Fin q × I → K) →ₗ[K] (U → K) where
  toFun z := Select.ev (fun j u => z (j,e u)) x
  map_add' := by intros;funext u;simp [Select.ev, series,add_mul,sum_add_distrib]
  map_smul' := by intros;funext u;simp [Select.ev, series,mul_sum,mul_assoc]

lemma center_zero (e : U → I) (x : Fin q → K) (hx : Function.Injective x)
    (z : Fin q × I → K) (hz : ∀ i, center e (x i) z = 0) (j : Fin q) (u : U) :
    z (j,e u) = 0 := by
  have h := Select.ev_roots x hx (fun j u => z (j,e u)) (fun _ => univ)
    (by simp) (fun u i _ => congrFun (hz i) u)
  exact congrFun (congrFun h j) u

variable [Fintype U] [Fintype V]

theorem paired (x : Fin q → K) (hx : Function.Injective x)
    (A : Matrix J (Fin q × (U ⊕ V)) K[X])
    (d : Fin q × (U ⊕ V) → ℕ) (bd : ∀ j i, (A j i).natDegree ≤ d i)
    (M N : Fin q → (U → K) →ₗ[K] (V → K))
    (rows : ∀ z, reduced A z = 0 → ∀ i,
      center Sum.inr (x i) z = M i (center Sum.inl (x i) z) ∧
      center Sum.inr (x i) z = N i (center Sum.inl (x i) z)) :
    ∃ T : Fin q → Submodule K (U → K),
      (∀ i y, y ∈ T i ↔ ∃ z, finiteTest A (∑ i, d i) z ∧
        (∀ h : Fin q, h.val < i.val → center Sum.inl (x h) z = 0) ∧
        center Sum.inl (x i) z = y) ∧
      (∀ i, T i ≤ LinearMap.ker (M i - N i)) ∧
      finrank (Fr K) (solutions A) = ∑ i, finrank K (T i) := by
  have inj : ∀ z, reduced A z = 0 → (∀ i, center Sum.inl (x i) z = 0) → z = 0 := by
    intro z h hz
    have hp : ∀ i, center Sum.inr (x i) z = 0 := by
      intro i; rw [(rows z h i).1,hz i,map_zero]
    funext ⟨j,u⟩
    cases u with
    | inl u => exact center_zero Sum.inl x hx z hz j u
    | inr v => exact center_zero Sum.inr x hx z hp j v
  obtain ⟨T,eq,rk⟩ := exact_traces A d bd (fun i => center Sum.inl (x i)) inj
  refine ⟨T,eq,?_,rk⟩
  intro i y hy
  obtain ⟨z,h,_,rfl⟩ := (eq i y).mp hy
  obtain ⟨h₁,h₂⟩ := rows z (reduce_eq A ((precision A d bd z).mp h)) i
  exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h₁.symm.trans h₂))

#print axioms paired
end
end Harborth.SplitAll.Trace
