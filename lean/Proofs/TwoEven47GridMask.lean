import Even47ColumnMoment

namespace Harborth.TwoEven47.Grid
open Even47 Even47.Ordered Even47.Path Finset
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J L : Slot a d}

/-- The four sums of (6.10), in source order x,y and target order s,t. -/
def support (a d : ℕ) (e : Powers) : Prop :=
  e.s+e.y+2 ≤ 2*a ∧ e.u+e.v+2 ≤ 2*d ∧
  e.s+e.v+3 ≤ a+d ∧ e.u+e.y+2 ≤ a+d

/-- Extend a vanishing test on two monomials to their spans. -/
theorem test {P Q : Powers → Prop}
    (m : Slot a d) (B : Slot a d →ₗ[K a d] K a d)
    (base : ∀ e, P e → ∀ f, Q f → B (m * mono e * rev (mono f)) = 0)
    (h : J ∈ spanOf P) (g : L ∈ spanOf Q) :
    B (m * J * rev L) = 0 := by
  induction h using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨e,he,rfl⟩ := hv
    change B (m * mono e * flipMap a d L) = 0
    induction g using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨f,hf,rfl⟩ := hw
      exact base e he f hf
    | zero => simp
    | add x y _ _ h g => rw [map_add,mul_add,map_add,h,g,add_zero]
    | smul c x _ h => rw [map_smul,mul_smul_comm,map_smul,h,smul_zero]
  | zero => simp
  | add x y _ _ h g => rw [mul_add,add_mul,map_add,h,g,add_zero]
  | smul c x _ h => rw [mul_smul_comm,smul_mul_assoc,map_smul,h,smul_zero]

def target (D : B1 a d) := (H D).comp (flipMap a d)

def defect (D : B1 a d) := R D - (H D + target D)

theorem shift_zero (D : B1 a d) {e f : Powers} (he : support a d e) (hf : support a d f)
    (i j : ℕ) (hi : i ≤ 1) (hj : j ≤ 1) :
    defect D (mono (shiftP e f.flip i j)) = 0 := by
  apply sub_eq_zero.mpr
  apply mon_split
  apply threshold <;> unfold support at he hf <;> simp only [shiftP,Powers.flip] <;> omega

theorem mask (D : B1 a d) (h : J ∈ spanOf (support a d)) (g : L ∈ spanOf (support a d)) :
    R D (wz a d * J * rev L) = H D (wz a d * J * rev L) + target D (wz a d * J * rev L) := by
  apply sub_eq_zero.mp
  change defect D _ = 0
  refine test (wz a d) (defect D) ?_ h g
  intro e he f hf
  rw [rev_mono, four_terms,map_add,map_add,map_add]
  simp only [shift_zero D he hf 0 0 (by decide) (by decide),shift_zero D he hf 0 1 (by decide) (by decide),
    shift_zero D he hf 1 0 (by decide) (by decide),shift_zero D he hf 1 1 (by decide) (by decide),add_zero]

#print axioms mask
end
end Harborth.TwoEven47.Grid
