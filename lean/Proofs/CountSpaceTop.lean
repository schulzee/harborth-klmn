import CountSpaceStep

/-! Card 224, Lemma 1. The gains are the dimensions of nested images
at a fixed nonnode. The node polynomial realizes the full target. -/
namespace Harborth.EvenStage.Positive.Filtration
open Polynomial Module Finset
variable {K ι α : Type} [Field K]
noncomputable section
variable (y : ι → K) (U : ι → Submodule K (α → K))

theorem space_zero : space y U 0 = ⊥ := by
  apply eq_bot_iff.mpr
  intro p hp
  change p = 0
  funext i
  have lt := mem_box.mp (mem_space.mp hp).1 i
  by_contra ne
  have nz : p i ≠ 0 := ne
  exact Nat.not_lt_zero _ ((natDegree_lt_iff_degree_lt nz).mpr lt)

theorem space_mono : Monotone (space y U) := by
  intro h k le p hp
  obtain ⟨b,u⟩ := mem_space.mp hp
  exact mem_space.mpr ⟨mem_box.mpr fun i => lt_of_lt_of_le (mem_box.mp b i)
    (by exact_mod_cast le),u⟩

variable [Fintype ι]

theorem top_image (z : K) (hz : ∀ i, y i ≠ z) :
    (space y U (Fintype.card ι + 1)).map (ev z) = ⊤ := by
  classical
  let Q : K[X] := ∏ i, (X - C (y i))
  have deg : Q.natDegree = Fintype.card ι := by simp [Q]
  have nz : Q.eval z ≠ 0 := by
    simp only [Q,eval_prod,eval_sub,eval_X,eval_C]
    exact prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (hz i).symm
  have zero (i) : Q.eval (y i) = 0 := by
    simp only [Q,eval_prod,eval_sub,eval_X,eval_C]
    exact prod_eq_zero (mem_univ i) (sub_self _)
  apply eq_top_iff.mpr
  intro v _
  let p : α → K[X] := fun a => C (v a / Q.eval z) * Q
  refine ⟨p,mem_space.mpr ⟨mem_box.mpr ?_,?_⟩,?_⟩
  · intro i
    apply lt_of_le_of_lt degree_le_natDegree
    have le : (p i).natDegree ≤ Fintype.card ι :=
      natDegree_mul_le.trans (by rw [natDegree_C,deg,zero_add])
    exact_mod_cast Nat.lt_succ_of_le le
  · intro i
    have eq : ev (y i) p = 0 := by funext a; simp [p,zero]
    rw [eq]
    exact Submodule.zero_mem _
  · funext a
    simp [p,div_mul_cancel₀ _ nz]

variable [Fintype α] [Infinite K]

omit [Field K] in
private theorem off_node : ∃ z : K, ∀ i, y i ≠ z := by
  obtain ⟨z,hz⟩ := (Set.finite_range y).infinite_compl.nonempty
  exact ⟨z,fun i eq => hz ⟨i,eq⟩⟩

theorem gain_mono : Monotone (fun h : ℕ =>
    (finrank K (space y U (h+1)) : ℤ) - (finrank K (space y U h) : ℤ)) := by
  obtain ⟨z,hz⟩ := off_node y
  intro h k le
  have lo := step y U h z hz
  have hi := step y U k z hz
  have ord := Submodule.finrank_mono
    (Submodule.map_mono (f:=ev z) (space_mono y U (show h+1 ≤ k+1 by omega)))
  dsimp only
  omega

theorem gain_top :
    (finrank K (space y U (Fintype.card ι+1)) : ℤ) -
      (finrank K (space y U (Fintype.card ι)) : ℤ) = (Fintype.card α : ℤ) := by
  obtain ⟨z,hz⟩ := off_node y
  have eq := step y U (Fintype.card ι) z hz
  rw [top_image y U z hz,finrank_top,finrank_pi] at eq
  omega

#print axioms space_zero
#print axioms gain_mono
#print axioms gain_top
end
end Harborth.EvenStage.Positive.Filtration
