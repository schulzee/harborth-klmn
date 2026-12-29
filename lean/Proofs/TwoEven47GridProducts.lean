import TwoEven47GridForm
namespace Harborth.TwoEven47.Grid
open Even47 Even47.Ordered Even47.Path Finset
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J L : Slot a d}

set_option maxHeartbeats 500000

theorem free (D : B1 a d) (h : J ∈ coreSpace a d ⊔ BSpace a d)
    (g : L ∈ coreSpace a d ⊔ ASpace a d) : form D J L = 0 := by
  have h' : rev J ∈ spanOf (fun e => e.s < a ∧ e.u+2 ≤ d) := by
    apply rev_span
    refine (show coreSpace a d ⊔ BSpace a d ≤ _ from sup_le (lift_span ?_) (lift_span ?_)) h
    all_goals simp only [core,fringeB,Powers.flip]; intros; omega
  have g' : L ∈ spanOf (fun e => e.s+2 ≤ a ∧ e.u < d) := by
    refine (show coreSpace a d ⊔ ASpace a d ≤ _ from sup_le (lift_span ?_) (lift_span ?_)) g
    all_goals simp only [core,fringeA]; intros; omega
  change H D (rev (wz a d * J * rev L)) = 0
  have eq : rev (wz a d * J * rev L) = wz a d * rev J * L := by
    funext i p q r; simp only [wz,rev,Pi.mul_apply]; ring
  rw [eq]
  refine bilinear _ ?_ h' g'
  intro e he f hf
  have t (i j : ℕ) (hi : i ≤ 1) (hj : j ≤ 1) : H D (mono (shiftP e f i j)) = 0 := by
    apply via_cyclic; simp only [short,shiftP]; omega
  rw [four_terms,map_add,map_add,map_add,t 0 0 (by decide) (by decide),t 0 1 (by decide) (by decide),
    t 1 0 (by decide) (by decide),t 1 1 (by decide) (by decide)]
  simp

theorem B_test (hy : L ∈ middleB D) (hx : J ∈ coreSpace a d ⊔ BSpace a d) :
    form D J L = 0 := by
  have h : (form D).flip L J = 0 := hy.2 J hx
  rw [LinearMap.flip_apply] at h
  exact h

theorem A_test (hx : J ∈ middleA D) (hy : L ∈ coreSpace a d ⊔ ASpace a d ⊔ middleB D) :
    form D J L = 0 := hx.2 L hy

theorem center_tests (h : J ∈ center D) (g : L ∈ center D) :
    form D J L = 0 := by
  have hg : L ∈ coreSpace a d ⊔ ASpace a d ⊔ middleB D :=
    (show center D ≤ coreSpace a d ⊔ ASpace a d ⊔ middleB D from
      sup_le_sup (sup_le_sup le_rfl inf_le_left) le_rfl) g
  have hl : coreSpace a d ⊔ BSpace a d ≤ LinearMap.ker ((form D).flip L) := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    rw [LinearMap.flip_apply]
    apply LinearMap.mem_ker.mp
    have l : coreSpace a d ⊔ ASpace a d ⊔ middleB D ≤ LinearMap.ker (form D x) := by
      refine sup_le ?_ ?_
      · intro y hy
        exact LinearMap.mem_ker.mpr (free D hx hy)
      · intro y hy
        exact LinearMap.mem_ker.mpr (B_test hy hx)
    exact l hg
  have hr : middleA D ≤ LinearMap.ker ((form D).flip L) := by
    intro x hx
    rw [LinearMap.mem_ker,LinearMap.flip_apply]
    exact A_test hx hg
  have sub : center D ≤ LinearMap.ker ((form D).flip L) :=
    sup_le (sup_le (le_sup_left.trans hl) hr) (inf_le_left.trans (le_sup_right.trans hl))
  simpa only [LinearMap.flip_apply] using LinearMap.mem_ker.mp (sub h)

#print axioms center_tests
end
end Harborth.TwoEven47.Grid
