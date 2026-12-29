import TwoEven47GridBasis
namespace Harborth.TwoEven47.Grid
open Even47 Even47.Ordered Even47.Path Finset
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J L : Slot a d}

open Module
/-- The three central summands in (6.9), before the tests. -/
def core (a d : ℕ) (e : Powers) := e.s+2 ≤ a ∧ e.u < d ∧ e.y < a ∧ e.v+2 ≤ d
def fringeA (a d : ℕ) (e : Powers) := e.s+2 ≤ a ∧ e.u < d ∧ e.y < a ∧ e.v+1 = d
def fringeB (a d : ℕ) (e : Powers) := e.s+1 = a ∧ e.u < d ∧ e.y < a ∧ e.v+2 ≤ d

abbrev Rect (a d : ℕ) := Fin (a-1) × Fin d × Fin a × Fin (d-1)
def powers (z : Rect a d) : Powers := ⟨z.2.1.val,z.1.val,z.2.2.2.val,z.2.2.1.val⟩

theorem core_dim (a d : ℕ) :
    finrank (K a d) (spanOf (a:=a) (d:=d) (core a d)) = a*(a-1)*d*(d-1) := by
  have inj : Function.Injective (powers (a:=a) (d:=d)) := by
    rintro ⟨x,y,s,t⟩ ⟨x',y',s',t'⟩ h
    simp only [powers,Powers.mk.injEq,Fin.val_inj] at h
    simp [h.1,h.2.1,h.2.2.1,h.2.2.2]
  have hi := independent powers inj (a:=a) (d:=d) (by
    rintro ⟨x,y,s,t⟩; simp only [support,powers]; omega)
  have eq : spanOf (a:=a) (d:=d) (core a d) =
      Submodule.span (K a d) (Set.range fun z : Rect a d => mono (powers z)) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨e,he,rfl⟩
      unfold core at he
      exact Submodule.subset_span ⟨(⟨e.s,by omega⟩,⟨e.u,by omega⟩,
        ⟨e.y,by omega⟩,⟨e.v,by omega⟩),rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨⟨x,y,s,t⟩,rfl⟩
      apply mon_mem; simp only [core,powers]; omega
  rw [eq,finrank_span_eq_card hi]
  simp only [Rect,Fintype.card_prod,Fintype.card_fin]
  ring

#print axioms core_dim
end
end Harborth.TwoEven47.Grid
