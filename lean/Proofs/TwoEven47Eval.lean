import TwoEven47Support
import TwoEven47Reduction

namespace Harborth.TwoEven47
open Even47 Even47.Cube Harborth.EvenStage.Positive.Filtration Module
noncomputable section
variable {a d n : ℕ}

theorem eval_step {k I : Type} [Field k] [Infinite k] [Fintype I]
    {y : Fin n → k} (hy : Function.Injective y) (U : Fin n → Submodule k (I → k))
    (W : Submodule k (I → k)) (h : ∀ i, U i ≤ W) {i : ℕ} (hi : i < n) :
    D y U (i+1) ≤ finrank k W + D y U i := by
  obtain ⟨z,hz⟩ := (Set.finite_range y).infinite_compl.nonempty
  have le : (space y U (i+1)).map (ev z) ≤ W := by
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨b,f⟩ := mem_space.mp hp
    exact mem_inside.mp (inside_of_nodes hy b (by simp; omega) (fun j => h j (f j))) z
  have e := step y U i z (fun i e => hz ⟨i,e⟩)
  have l := Submodule.finrank_mono le
  unfold D
  omega

variable (B : Table a d n)

def localA (j : ℕ) (c : Fin n) := supported (grid c B) j ⊓ LinearMap.ker (zeroA a d j).mulVecLin
def localB (j : ℕ) (c : Fin n) := supported (grid c B) j ⊓ LinearMap.ker (zeroB a d j).mulVecLin

def dimA (y : Fin n → K a d) (j : ℕ) := D y (localA B j)
def dimB (y : Fin n → K a d) (j : ℕ) := D y (localB B j)

variable {y : Fin n → K a d} (b : Fin n)

theorem evalA [Infinite (K a d)] (hy : Function.Injective y) (j i : ℕ) (hi : i < n) :
    dimA B y j (i+1) ≤ finrank (K a d) (spaceA (grid b B) j) + dimA B y j i := by
  apply eval_step hy _ _ _ hi
  intro c f hf
  have h := includeA hf.1 hf.2
  unfold spaceA at h
  rw [hub_moments B b c] at h
  exact h

theorem evalB [Infinite (K a d)] (hy : Function.Injective y) (j i : ℕ) (hi : i < n) :
    dimB B y j (i+1) ≤ finrank (K a d) (spaceB (grid b B) j) + dimB B y j i := by
  apply eval_step hy _ _ _ hi
  intro c f hf
  have h := includeB hf.1 hf.2
  unfold spaceB at h
  rw [hub_moments B b c] at h
  exact h

#print axioms evalA
#print axioms evalB
end
end Harborth.TwoEven47
