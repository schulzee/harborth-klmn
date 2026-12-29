import TwoEven47GridProducts
import TwoEven47GridSwap
namespace Harborth.TwoEven47.Grid
open Even47 Even47.Ordered Even47.Path Finset
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J L : Slot a d}

theorem via_form (D : B1 a d) (J L : Slot a d) :
    form D J L = H D (wz a d * rev J * L) := by
  change H D (rev (wz a d * J * rev L)) = _
  congr 1
  funext i p q r; simp only [wz,rev,Pi.mul_apply]; ring

theorem B_high (D : B1 a d) (g : L ∈ BSpace a d)
    (v : ∀ G ∈ GSpace a d, form D G L = 0) : L ∈ middleB D := by
  refine ⟨g,?_⟩
  have k : spanOf (fun e => core a d e ∨ fringeB a d e) ≤ LinearMap.ker ((form D).flip L) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,he,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [LinearMap.flip_apply]
    unfold core fringeB at he
    by_cases h : e.y+1 = a
    · refine v _ ⟨mono (high e),mon_mem _ ?_,?_⟩
      · simp only [fringeB,high]; omega
      · rw [hi_mono]; rfl
    have h' : rev (mono (a:=a) (d:=d) e) ∈ spanOf (low a d) := by
      rw [rev_mono]
      apply mon_mem; simp only [low,Powers.flip]; omega
    rw [via_form]
    refine bilinear _ ?_ h' g
    intro x hx y hy
    have t (i j : ℕ) (hi : i ≤ 1) (hj : j ≤ 1) : H D (mono (shiftP x y i j)) = 0 := by
      apply via_cyclic; unfold low at hx; unfold fringeB at hy
      simp only [short,shiftP]; omega
    rw [four_terms,map_add,map_add,map_add,t 0 0 (by decide) (by decide),t 0 1 (by decide) (by decide),
      t 1 0 (by decide) (by decide),t 1 1 (by decide) (by decide)]
    simp
  have j : coreSpace a d ⊔ BSpace a d ≤ spanOf (fun e => core a d e ∨ fringeB a d e) :=
    sup_le (lift_span fun _ => Or.inl) (lift_span fun _ => Or.inr)
  intro x hx
  exact LinearMap.mem_ker.mp (k (j hx))

#print axioms B_high
end
end Harborth.TwoEven47.Grid
