import Even47Slot
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path
noncomputable section
variable {a d : ℕ}

def spanOf (P : Powers → Prop) : Submodule (K a d) (Slot a d) :=
  Submodule.span (K a d) {v | ∃ e, P e ∧ v = mono e}

theorem mon_mem {P : Powers → Prop} (e : Powers) (he : P e) :
    mono e ∈ spanOf (a:=a) (d:=d) P := Submodule.subset_span ⟨e,he,rfl⟩

theorem bilinear {P Q : Powers → Prop} (B : Slot a d →ₗ[K a d] K a d)
    (base : ∀ e, P e → ∀ f, Q f → B (wz a d * mono e * mono f) = 0)
    {v w : Slot a d} (hv : v ∈ spanOf P) (hw : w ∈ spanOf Q) :
    B (wz a d * v * w) = 0 := by
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨e,he,rfl⟩ := h
    induction hw using Submodule.span_induction with
    | mem w h =>
      obtain ⟨f,hf,rfl⟩ := h
      exact base e he f hf
    | zero => simp
    | add x y _ _ h g => rw [mul_add,map_add,h,g,add_zero]
    | smul c x _ h => rw [mul_smul_comm,map_smul,h,smul_zero]
  | zero => simp
  | add x y _ _ h g => rw [mul_add,add_mul,map_add,h,g,add_zero]
  | smul c x _ h => rw [mul_smul_comm,smul_mul_assoc,map_smul,h,smul_zero]

def shiftP (e f : Powers) (i j : ℕ) : Powers :=
  ⟨e.u+f.u+i,e.s+f.s+j,e.v+f.v+(1-i),e.y+f.y+(1-j)⟩

theorem four_terms (e f : Powers) :
    wz a d * mono e * mono f =
      mono (shiftP e f 0 0) + mono (shiftP e f 0 1) +
      mono (shiftP e f 1 0) + mono (shiftP e f 1 1) := by
  funext i p q r
  simp only [wz,Pi.mul_apply,Pi.add_apply,mono,shiftP,pow_add,Nat.sub_zero,
    Nat.sub_self,pow_zero,pow_one]
  ring

def low (a d : ℕ) (e : Powers) := e.s+2 ≤ a ∧ e.u+2 ≤ d
def safe (a d : ℕ) (e : Powers) := e.u+e.v+3 ≤ 2*d ∧ e.s+e.y+3 ≤ 2*a ∧
  e.u+e.y+3 ≤ a+d ∧ e.s+e.v+3 ≤ a+d

theorem low_pair (D : B1 a d) {v w : Slot a d}
    (hv : v ∈ spanOf (low a d)) (hw : w ∈ spanOf (low a d)) :
    H D (wz a d * v * w) = 0 := by
  refine bilinear _ ?_ hv hw
  intro e he f hf
  rw [four_terms]
  unfold low at *
  have t (i j : ℕ) (hi : i ≤ 1) (hj : j ≤ 1) : H D (mono (shiftP e f i j)) = 0 := by
    apply via_cyclic; simp only [short,shiftP]; omega
  simp only [map_add,t 0 0 (by decide) (by decide), t 0 1 (by decide) (by decide),
    t 1 0 (by decide) (by decide),t 1 1 (by decide) (by decide),add_zero]

theorem split_pair (D : B1 a d) {v w : Slot a d}
    (hv : v ∈ spanOf (safe a d)) (hw : w ∈ spanOf (safe a d)) :
    R D (wz a d * v * w) = H D (wz a d * v * w) + H D (rev (wz a d * v * w)) := by
  let B := R D - (H D + (H D).comp (flipMap a d))
  apply sub_eq_zero.mp
  change B _ = 0
  refine bilinear B ?_ hv hw
  intro e he f hf
  have t (i j : ℕ) (hi : i ≤ 1) (hj : j ≤ 1) : B (mono (shiftP e f i j)) = 0 := by
    apply sub_eq_zero.mpr
    apply mon_split
    apply threshold <;> unfold safe at he hf <;> simp only [shiftP] <;> omega
  rw [four_terms,map_add,map_add,map_add,t 0 0 (by decide) (by decide),
    t 0 1 (by decide) (by decide),t 1 0 (by decide) (by decide),t 1 1 (by decide) (by decide)]
  simp

#print axioms low_pair
#print axioms split_pair
end
end Harborth.Even47.Ordered
