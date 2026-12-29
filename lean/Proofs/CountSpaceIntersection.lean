import CountSpaceBound
import CountSpaceProject
import CountSpaceTop
import CountSpaceSums

namespace Harborth.EvenStage.Positive.Filtration
open Polynomial Module Finset
noncomputable section
variable {K ι α : Type} [Field K] [Fintype α] [Fintype ι]

variable (y : ι → K) (U : ι → Submodule K (α → K))
def D (h : ℕ) : ℤ := finrank K (space y U h)
def part (W : Submodule K (α → K)) (h : ℕ) : ℤ :=
  finrank K (space y U h ⊓ inside W : Submodule K (α → K[X]))

omit [Fintype ι] in
lemma D_zero : D y U 0 = 0 := by simp [D,space_zero]
omit [Fintype ι] in
lemma part_zero (W : Submodule K (α → K)) : part y U W 0 = 0 := by
  simp [part,space_zero]

variable [Infinite K] (hy : Function.Injective y) (W : ι → Submodule K (α → K))
    (disj : ∀ i, Disjoint (U i) (W i))
include hy disj

theorem level (h : ℕ) :
    ∑ i, (part y U (W i) (h+1) - part y U (W i) h) ≤
      h*k (D y U) h - D y U h := by
  classical
  have bound := pool_bound y U h
  rw [pool_dim y U h hy univ] at bound
  refine le_trans ?_ (show (∑ i, ((finrank K (loose y U h i) : ℤ) -
      finrank K (space y U h))) ≤ h*k (D y U) h - D y U h by unfold k D; omega)
  apply sum_le_sum
  intro i _
  have cmp := project y U h W disj i
  have eq := step_at y U h (y i)
  unfold part loose
  omega

theorem intersection :
    ∑ i, ∑ j, (finrank K (U j ⊓ W i : Submodule K (α → K)) : ℤ) ≤
      ∑ e ∈ range (Fintype.card ι+1), (e:ℤ)*(Fintype.card ι-e)*w (D y U) e := by
  rw [← sum_variance _ (D_zero y U)]
  have le := sum_le_sum (s:=range (Fintype.card ι)) (fun h _ => level y U hy W disj h)
  rw [sum_comm] at le
  refine le_trans (le_of_eq (sum_congr rfl ?_)) le
  intro i _
  rw [sum_range_sub (part y U (W i)),part_zero,sub_zero]
  unfold part
  rw [space_inside_dim hy U, Nat.cast_sum]

#print axioms intersection
end
end Harborth.EvenStage.Positive.Filtration

