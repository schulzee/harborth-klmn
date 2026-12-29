import FamilyWeights

namespace Harborth.Family.Separation
open Polynomial nonZeroDivisors
variable {K L : Type} [Field K] [Field L] [Algebra K[X] L] [IsFractionRing K[X] L]

noncomputable def linField (A : Fin 4 → K) (ρ : Fin 4 → L) :=
  ∑ j, algebraMap K[X] L (C (A j)) * ρ j

/-- The two tests after substituting the paper's representation.
    Multiply (allmom) by D², then multiply (kmom) by D, apply Λ₀
    and use the representation's second identity to replace Λ₀w₀.
    All coefficients in these equations except c and ρ lie in K[X]. -/
theorem field (w : Weights K) (c : L) (ρ : Fin 4 → L) (a : K) (A : Fin 10 → K)
    (B : Fin 4 → K) (B' : Fin 10 → Fin 4 → K)
    (b : Fin 4 → K) (F : Fin 4 → Fin 10 → K) (G : Fin 4 → Fin 4 → K)
    (top : c ≠ 0 → ∑ i, (w.U i).leadingCoeff^2 * A i ≠ 0)
    (allmom : c * algebraMap K[X] L (w.high a A) = algebraMap K[X] L w.D *
      (linField B ρ + ∑ i, algebraMap K[X] L (w.U i) * linField (B' i) ρ))
    (kmom : ∀ t, algebraMap K[X] L (w.D * X) * ρ t =
      c * algebraMap K[X] L (w.mid (b t) (F t)) + algebraMap K[X] L w.D * linField (G t) ρ) :
    c = 0 ∧ ρ = 0 := by
  let f := algebraMap K[X] L
  have fi := IsFractionRing.injective K[X] L
  let r : Option (Fin 4) → L := fun i => Option.elim i c ρ
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite K[X]⁰ r
  have dn : f d ≠ 0 := (fi.ne (nonZeroDivisors.ne_zero d.property)).trans_eq (map_zero f)
  have clear (i) : ∃ p : K[X], f p = f d * r i := by
    obtain ⟨p,hp⟩ := hd i
    exact ⟨p,by simpa only [Algebra.smul_def] using hp⟩
  choose p ep using clear
  let q : Fin 4 → K[X] := fun i => p (some i)
  have eq (i) : f (q i) = f d * ρ i := ep (some i)
  have ec : f (p none) = f d * c := ep none
  have liftB (T : Fin 4 → K) : f (lin T q) = f d * linField T ρ := by
    rw [lin,map_sum,linField,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [map_mul,eq]
    exact mul_left_comm _ _ _
  have liftU : f (∑ i, w.U i * lin (B' i) q) =
      f d * ∑ i, f (w.U i) * linField (B' i) ρ := by
    rw [map_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,liftB]
    exact mul_left_comm _ _ _
  have a0 : p none ≠ 0 → ∑ i, (w.U i).leadingCoeff^2 * A i ≠ 0 := by
    intro h
    apply top
    intro z
    apply h
    apply fi
    rw [map_zero]
    exact ec.trans (by rw [z,mul_zero])
  have a1 : p none * w.high a A = w.low B B' q := by
    apply fi
    change f _ = f _
    rw [Weights.low,map_mul,map_mul,map_add,liftU,liftB,ec,mul_assoc,allmom]
    change f d * (f w.D * (linField B ρ + ∑ i, f (w.U i) * linField (B' i) ρ)) = _
    ring
  have a2 (t) : w.D * X * q t = p none * w.mid (b t) (F t) + w.D * lin (G t) q := by
    apply fi
    change f _ = f _
    rw [map_mul,eq,map_add,map_mul f (p none),map_mul f w.D (lin (G t) q),ec,liftB,mul_left_comm _ (f d),kmom]
    change f d * (c * f _ + f w.D * linField (G t) ρ) = _
    ring
  obtain ⟨zc,zr⟩ := w.separate _ _ _ _ _ _ _ _ _ a0 a1 a2
  constructor
  · rw [zc,map_zero] at ec
    exact (mul_eq_zero.mp ec.symm).resolve_left dn
  · funext t
    have e := eq t
    rw [zr,Pi.zero_apply,map_zero] at e
    exact (mul_eq_zero.mp e.symm).resolve_left dn

#print axioms field
end Harborth.Family.Separation
