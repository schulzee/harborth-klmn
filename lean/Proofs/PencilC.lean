import PencilB
namespace Harborth.BasePaper.Pencil
open Harborth.Upper
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {l m n a b c w : ℕ}
    (L : Nodes K l m n) (D : TripArc.Stars l m n)

/-- The all-odd spectral obligation expressed directly on the local kernels
and on the odd support, before the choice of an abstract witness. -/
def Faces (a b c : ℕ) : Prop :=
  ∃ F : Type, ∀ z : Tensor K (h a b c),
    (∀ v f, starBilin L D c c (cap a b c v) (cap a b c v) v (push (restrict L a b c v) z) f = 0) →
    xp L D a b c (symmMap K _ z) = 0 →
      Nonempty (FaceData (Vec K (h a b c)) F (weighted (Xmat L a b c) (weight L) z))

variable [CharP K 2] [Infinite K]

theorem dataC
    (L : Nodes K (2*a+1) (2*b+1) (2*c+1))
    (D : TripArc.Stars (2*a+1) (2*b+1) (2*c+1)) (hw : D.cr ≤ w)
    (kp : Joint L D a b c)
    (hs : ∀ v, LocalSym L D c c (cap a b c v) (cap a b c v) v)
    (hf : Faces L D a b c) :
    ∃ (W : CData K a b c w) (F : Type),
      Nonempty (∀ v : W.diag, FaceData (Vec K (h a b c)) F v.val) := by
  let W := witness L D (a:=a) (b:=b) (c:=c) (A:=a) (B:=b) (C:=c)
    (by omega) (by omega) (by omega) kp kp (star_kernel L D hs)
  obtain ⟨F,hF⟩ := hf
  refine ⟨W.pad hw,F,⟨fun v => Classical.choice ?_⟩⟩
  have h : v.val ∈ W.diag := by rw [← W.diag_pad hw]; exact v.property
  obtain ⟨z,hz,eq⟩ := h
  rw [← eq]
  exact hF z (fun i => star_test L D i z (W.bzero hz).1) (xq_ker L D _ _ _ _ (W.bzero hz).2)

#print axioms dataC
end
end Harborth.BasePaper.Pencil
