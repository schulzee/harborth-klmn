import TwoEven47GridSelect
namespace Harborth.TwoEven47.Grid
open Even47 Even47.Ordered Even47.Path Finset
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J L : Slot a d}

open Module
abbrev Space (a d : ℕ) := Submodule (K a d) (Slot a d)
abbrev coreSpace (a d : ℕ) : Space a d := spanOf (core a d)
abbrev ASpace (a d : ℕ) : Space a d := spanOf (fringeA a d)
abbrev BSpace (a d : ℕ) : Space a d := spanOf (fringeB a d)

theorem lift_span {P Q : Powers → Prop} (g : ∀ e, P e → Q e) :
    (spanOf (a:=a) (d:=d) P) ≤ spanOf Q := by
  apply Submodule.span_le.mpr
  rintro _ ⟨e,he,rfl⟩
  exact mon_mem _ (g _ he)

theorem core_support (a d : ℕ) : coreSpace a d ≤ spanOf (support a d) :=
  lift_span (by unfold core support; intros; omega)

theorem A_support (a d : ℕ) : ASpace a d ≤ spanOf (support a d) :=
  lift_span (by unfold fringeA support; intros; omega)

theorem B_support (a d : ℕ) : BSpace a d ≤ spanOf (support a d) :=
  lift_span (by unfold fringeB support; intros; omega)

theorem center_size {U V : Space a d} (h : U ≤ ASpace a d) (g : V ≤ BSpace a d) :
    finrank (K a d) (coreSpace a d ⊔ U ⊔ V : Space a d) =
      a*(a-1)*d*(d-1) + finrank (K a d) U + finrank (K a d) V := by
  have du : Disjoint (coreSpace a d) U := by
    refine Disjoint.mono_right h (disjoint ?_ ?_ ?_) <;>
      simp only [core,support,fringeA] <;> intros <;> omega
  have dv : Disjoint (coreSpace a d ⊔ U) V := by
    have l : coreSpace a d ⊔ U ≤ spanOf (fun e => core a d e ∨ fringeA a d e) :=
      sup_le (lift_span fun _ => Or.inl) (h.trans (lift_span fun _ => Or.inr))
    refine Disjoint.mono l g (disjoint ?_ ?_ ?_) <;>
      simp only [core,support,fringeA,fringeB] <;> intros <;> omega
  have e := Submodule.finrank_sup_add_finrank_inf_eq (coreSpace a d) U
  have f := Submodule.finrank_sup_add_finrank_inf_eq (coreSpace a d ⊔ U) V
  rw [du.eq_bot,finrank_bot,add_zero,coreSpace,core_dim] at e
  rw [dv.eq_bot,finrank_bot,add_zero,coreSpace,e] at f
  exact f

#print axioms center_size
end
end Harborth.TwoEven47.Grid
