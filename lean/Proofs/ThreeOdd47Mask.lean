import ThreeOdd47MaskFree
namespace Harborth.ThreeOdd47.Slot
open Finset MvPolynomial Harborth.BasePaper.Pencil
open Harborth.ThreeOdd47.Mixed (entry)
noncomputable section
variable {a b : ℕ} (G : B1 a b 1) {f : Poly a b}

theorem fold_span {C : Kernel a b} {P : Pred} (hf : f ∈ span a b P)
    (h : ∀ i j k l, P i j k l → fold C (mono i j k l) = 0) : fold C f = 0 := by
  apply LinearMap.mem_ker.mp
  refine Submodule.span_le.mpr ?_ hf
  rintro _ ⟨i,j,k,l,he,rfl⟩
  exact h i j k l he

theorem free_target (hf : f ∈ span a b (fun _ _ s t => s < 2*a ∧ t < 2*b)) : M G f = 0 := by
  apply fold_span hf
  intro i j k l h
  let A : Kernel a b := fun p q => entry G (.inl p) (starC 0 (.inl q.1))
  let B : Kernel a b := fun p q => entry G (.inl p) (starC 0 (.inr q.2))
  rw [show spoke G = A+B from rfl,fold_add,freeT A h.2 (by intros; rfl),
    freeS B h.1 (by intros; rfl),add_zero]

theorem delta_zero (hx : xi ∣ f) : fold deltaX f = 0 := by
  obtain ⟨g,rfl⟩ := hx
  rw [fold_apply]
  refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
  by_cases h : p.1 = q.1
  · simp [atPair,xi,h,CharTwo.add_self_eq_zero]
  simp [deltaX,h]

theorem mask_rule (hf : f ∈ four a b (4*a) (4*b) (2*a+2*b) (2*a+2*b)) (hx : xi ∣ f) :
    R G f = M G f + M G (rev f) := by
  unfold four at hf
  have h0 : fold deltaY f = 0 := by
    apply fold_span hf
    intro i j k l h
    by_cases hi : i < 2*a
    · exact freeX _ hi (by intros; rfl)
    exact freeS _ (by omega) (by intros; rfl)
  have h1 : fold (atom G 0 0) f = 0 := by
    apply fold_span hf
    intro i j k l h
    by_cases hi : j < 2*b
    · exact freeY _ hi (by intros; rfl)
    exact freeT _ (by omega) (by intros; rfl)
  have h2 : fold (atom G 0 1) f = 0 := by
    apply fold_span hf
    intro i j k l h
    by_cases hi : j < 2*b
    · exact freeY _ hi (by intros; rfl)
    exact freeS _ (by omega) (by intros; rfl)
  have h3 : fold (atom G 1 0) f = 0 := by
    apply fold_span hf
    intro i j k l h
    by_cases hi : i < 2*a
    · exact freeX _ hi (by intros; rfl)
    exact freeT _ (by omega) (by intros; rfl)
  have h4 : fold (atom G 1 1) f = 0 := by
    apply fold_span hf
    intro i j k l h
    by_cases hi : i < 2*a
    · exact freeX _ hi (by intros; rfl)
    exact freeS _ (by omega) (by intros; rfl)
  unfold R M
  rw [expand]
  simp only [fold_add,fold_rev,delta_zero hx,h0,h1,h2,h3,h4,add_zero]

#print axioms free_target
#print axioms mask_rule
end
end Harborth.ThreeOdd47.Slot
