import ResidueDoubleStars
namespace Harborth.ResidueDouble
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a b c : ℕ} {F : Tensor K} {D : Labels K a b c}
def flip (F : Tensor K) : Tensor K := fun p q => F p.swap q.swap

def Labels.flip (D : Labels K a b c) : Labels K b a c :=
  ⟨D.t,D.s,D.w,D.ti,D.si,D.wi,fun j i k => by rw [add_comm]; exact D.sep i j k⟩

lemma swap_line (x z : K) : (line z x).swap = line z (x+z) := by
  simp [line,twice]

theorem Caps.flip (h : Caps a b c F) : Caps b a c (ResidueDouble.flip F) where
  symm p q := h.symm _ _
  zero p := h.zero _
  A p y := h.B _ _
  B p x := h.A _ _
  C p z := by
    rw [Nat.add_comm]
    exact ((h.C p.swap z).shift z).eq (by intro x; simp [ResidueDouble.flip,swap_line])

theorem Adj.flip (h : Caps a b c F) (e : Adj D F) : Adj D.flip (ResidueDouble.flip F) where
  A i := e.B i
  B j := e.A j
  C k i j := by
    unfold ResidueDouble.flip
    rw [swap_line,swap_line]
    exact starC h e k _ _
end
end Harborth.ResidueDouble
