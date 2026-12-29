import SplitAllAdjugate
namespace Harborth.SplitAll.Trace
open Harborth.EvenStage.OrderOne.Shift Module Polynomial LinearMap Matrix Finset
noncomputable section
variable {K I J U V : Type} [Field K] [Fintype I] [Fintype J] {q : ℕ}
set_option maxHeartbeats 1600000

def remain (S : Submodule K (I → K)) (X : Fin q → (I → K) →ₗ[K] (U → K)) (n : ℕ) :
    Submodule K (I → K) where
  carrier := {z | z ∈ S ∧ ∀ i : Fin q, i.val < n → X i z = 0}
  zero_mem' := ⟨S.zero_mem,by simp⟩
  add_mem' := fun ⟨hz,z⟩ ⟨hw,w⟩ => ⟨S.add_mem hz hw,fun i h => by rw [map_add,z i h,w i h,add_zero]⟩
  smul_mem' := fun c _ ⟨hz,z⟩ => ⟨S.smul_mem c hz,fun i h => by rw [map_smul,z i h,smul_zero]⟩

def traceAt (S : Submodule K (I → K)) (X : Fin q → (I → K) →ₗ[K] (U → K)) (i : Fin q) :=
  (remain S X i.val).map (X i)

theorem trace_sum (S : Submodule K (I → K)) (X : Fin q → (I → K) →ₗ[K] (U → K))
    (inj : ∀ z ∈ S, (∀ i, X i z = 0) → z = 0) :
    finrank K S = ∑ i, finrank K (traceAt S X i) := by
  have step (i : Fin q) : remain S X (i.val+1) = remain S X i.val ⊓ ker (X i) := by
    ext z
    constructor
    · rintro ⟨hz,h⟩
      exact ⟨⟨hz,fun j hj => h j (by omega)⟩,mem_ker.mpr (h i (by omega))⟩
    rintro ⟨⟨hz,h⟩,e⟩
    refine ⟨hz,fun j hj => ?_⟩
    by_cases ij : j = i
    · subst j;exact mem_ker.mp e
    exact h j (by omega)
  have first : remain S X 0 = S := by ext; simp [remain]
  have last : remain S X q = ⊥ := by
    apply eq_bot_iff.mpr
    rintro z ⟨hz,h⟩
    exact inj z hz (fun i => h i i.isLt)
  let a := fun n => finrank K (remain S X n)
  have eq (i : Fin q) : finrank K (traceAt S X i) + a (i.val+1) = a i.val := by
    unfold a
    rw [step]
    exact Projection.count _ _
  have telesc (n) (hn : n ≤ q) :
      (∑ i : Fin q with i.val < n, finrank K (traceAt S X i)) + a n = a 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      let i : Fin q := ⟨n,hn⟩
      have split : univ.filter (fun j : Fin q => j.val < n+1) =
          insert i (univ.filter (fun j : Fin q => j.val < n)) := by
        ext j;simp [i,Fin.ext_iff];omega
      rw [split,sum_insert (by simp [i]),add_comm (finrank K _),add_assoc,eq i]
      exact ih (by omega)
  have e := telesc q le_rfl
  unfold a at e
  rw [last, first] at e
  simpa [Fin.isLt] using e.symm

theorem exact_traces (A : Matrix J I K[X]) (d : I → ℕ) (bd : ∀ j i, (A j i).natDegree ≤ d i)
    (X : Fin q → (I → K) →ₗ[K] (U → K))
    (inj : ∀ z, reduced A z = 0 → (∀ i, X i z = 0) → z = 0) :
    ∃ T : Fin q → Submodule K (U → K),
      (∀ i y, y ∈ T i ↔ ∃ z, finiteTest A (∑ i, d i) z ∧
        (∀ h, h.val < i.val → X h z = 0) ∧ X i z = y) ∧
      finrank (Fr K) (solutions A) = ∑ i, finrank K (T i) := by
  refine ⟨traceAt (red (solutions A)) X,?_,?_⟩
  · intro i y
    simp_rw [precision A d bd]
    exact ⟨fun ⟨z,⟨h,e⟩,g⟩ => ⟨z,h,e,g⟩,fun ⟨z,h,e,g⟩ => ⟨z,⟨h,e⟩,g⟩⟩
  rw [← rank_red]
  exact trace_sum _ _ (fun z mem => inj z (reduce_eq A mem))

#print axioms exact_traces
end
end Harborth.SplitAll.Trace
