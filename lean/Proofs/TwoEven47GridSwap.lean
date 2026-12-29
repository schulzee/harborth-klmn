import TwoEven47GridForm
namespace Harborth.TwoEven47.Grid
open Even47 Even47.Ordered Even47.Path Finset
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J L : Slot a d}

def swapX (a d : ℕ) : Slot a d →ₗ[K a d] Slot a d where
  toFun J := fun i p q r => J i r q p
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def high (e : Powers) : Powers := ⟨e.u,e.y,e.v,e.s⟩
theorem hi_mono (e : Powers) : swapX a d (mono e) = mono (high e) := by
  funext i p q r
  change mono e i r q p = _
  simp only [mono,high]; ring

def GSpace (a d : ℕ) := (BSpace a d).map (swapX a d)

theorem hi_support (a d : ℕ) : GSpace a d ≤ coreSpace a d ⊔ BSpace a d := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨e,he,rfl⟩
  apply Submodule.mem_comap.mpr
  rw [hi_mono]
  unfold fringeB at he
  by_cases t : e.y+1 = a
  · apply Submodule.mem_sup_right
    apply mon_mem; simp only [fringeB,high]; omega
  · apply Submodule.mem_sup_left
    apply mon_mem; simp only [core,high]; omega

theorem gdim (a d : ℕ) : Module.finrank (K a d) (GSpace a d) =
    Module.finrank (K a d) (BSpace a d) := by
  refine (Submodule.equivMapOfInjective (swapX a d) ?_ (BSpace a d)).finrank_eq.symm
  intro f g h
  exact congrArg (swapX a d) h

#print axioms hi_support
#print axioms gdim
end
end Harborth.TwoEven47.Grid
