import StripJointAlt

/-! Card 120. Equivalence between the matrix criterion of the
three-pencil proof and the four-variable contact kernel, for each drawing. -/
namespace Harborth.BasePaper.Pencil.Strip
open Harborth.Collision MvPolynomial Finset
noncomputable section
variable {K : Type} [Field K] {l m n a b c : ℕ}

variable [CharP K 2] (L : Nodes K l m n) (D : TripArc.Stars l m n)

theorem joint_iff_ker (a b c : ℕ) :
    Joint L D a b c ↔ ∀ J, Ker L D a b c J → J = 0 := by
  rw [Pencil.joint_iff]
  constructor
  · rintro joint J ⟨sup,alt,contact⟩
    have eq := encode_decode sup alt
    have z : decodeP a b c J = 0 := by
      apply joint
      intro e d meets
      rw [← encodeP_value,eq]
      exact contact e d meets
    rw [← eq,z]
    simp [encodeP]
  · intro zero f contact
    have z : encodeP a b c f = 0 := by
      apply zero
      refine ⟨encodeP_support _,encodeP_alt _,?_⟩
      intro e d meets
      rw [encodeP_value]
      exact contact e d meets
    rw [← decode_encode f,z]
    funext t
    simp [decodeP]

#print axioms joint_iff_ker
end
end Harborth.BasePaper.Pencil.Strip
