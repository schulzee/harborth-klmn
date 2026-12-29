import DetectorDeriv
import DetectorRows
import Mathlib.Algebra.TrivSqZeroExt.Basic

namespace Harborth.Paper2
open TrivSqZeroExt
variable {n : ℕ}
abbrev Velocity (K : Type) [Field K] := Derivation ℤ K K

private theorem split_deriv {K : Type} [Field K] (F : K →+* TrivSqZeroExt K K)
    (h : ∀ x, (F x).fst = x) : ∃ D : Derivation ℤ K K, ∀ x, D x = (F x).snd := by
  let d := ((sndHom K K).toAddMonoidHom.comp F.toAddMonoidHom).toIntLinearMap
  refine ⟨{ toLinearMap := d, map_one_eq_zero' := ?_, leibniz' := ?_ }, fun x => rfl⟩
  · change (F 1).snd = 0
    rw [map_one,snd_one]
  · intro x y
    change (F (x*y)).snd = x • (F y).snd + y • (F x).snd
    rw [map_mul,snd_mul,h,h]
    simp [mul_comm]

/-- Give the rational function field arbitrary velocities at its generators.
A dual-number substitution lifts through localization because its first
component is the canonical inclusion of the polynomial ring. -/
theorem generic_velocity (v : Fin n → GenField n (ZMod 2)) :
    ∃ D : Velocity (GenField n (ZMod 2)),
      ∀ i, D (genNodes n (ZMod 2) i) = v i := by
  let A := MvPolynomial (Fin n) (ZMod 2)
  let K := GenField n (ZMod 2)
  let π := (fstHom K K K).toRingHom
  let g : A →+* TrivSqZeroExt K K := MvPolynomial.eval₂Hom
    ((inlHom K K).comp (genBaseHom n (ZMod 2)))
    (fun i => inl (genNodes n (ZMod 2) i) + inr (v i))
  have hπ : π.comp g = algebraMap A K := by
    apply MvPolynomial.ringHom_ext
    · intro r; rw [RingHom.comp_apply]; unfold g; rw [MvPolynomial.eval₂Hom_C]; rfl
    · intro i; rw [RingHom.comp_apply]; unfold g; rw [MvPolynomial.eval₂Hom_X']; simp [π, genNodes]; rfl
  have unit : ∀ y : nonZeroDivisors A, IsUnit (g y.val) := by
    intro y
    rw [isUnit_iff_isUnit_fst]
    change IsUnit ((π.comp g) y.val)
    rw [hπ]
    exact IsLocalization.map_units K y
  let F : K →+* TrivSqZeroExt K K := IsLocalization.lift unit
  have hF : π.comp F = RingHom.id K := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors A)
    apply RingHom.ext; intro x
    simp only [RingHom.comp_apply,RingHom.id_apply,F,IsLocalization.lift_eq]
    exact DFunLike.congr_fun hπ x
  obtain ⟨D,e⟩ := split_deriv F (fun x => DFunLike.congr_fun hF x)
  refine ⟨D, fun i => ?_⟩
  rw [e]
  change ((IsLocalization.lift unit : K →+* TrivSqZeroExt K K)
    (algebraMap A K (MvPolynomial.X i))).snd = v i
  rw [IsLocalization.lift_eq]; unfold g; rw [MvPolynomial.eval₂Hom_X']; simp

#print axioms generic_velocity

noncomputable def momentVelocity (n a : ℕ) : Velocity (GenField n (ZMod 2)) :=
  (generic_velocity (fun i => lagWt (genNodes n (ZMod 2)) i * genNodes n (ZMod 2) i ^ a)).choose

theorem momentVelocity_act (n a : ℕ) (i : Fin n) :
    momentVelocity n a (genNodes n (ZMod 2) i) =
      lagWt (genNodes n (ZMod 2)) i * genNodes n (ZMod 2) i ^ a :=
  (generic_velocity (fun i => lagWt (genNodes n (ZMod 2)) i * genNodes n (ZMod 2) i ^ a)).choose_spec i

/-- Generic form of the paper's two derivative identities. This version has
no derivation hypotheses. -/
theorem generic_extended_test {a b : ℕ} (ha : 2*a ≤ n) (hb : 2*b+1 ≤ n)
    (L : Tournament (Fin n)) (S : Fin n → Fin n → GenField n (ZMod 2)) :
    let w := genNodes n (ZMod 2)
    let d := momentVelocity n (2*a) (phiTable L w S)
    momentVelocity n (2*b+1) d + (if 2*b+1=n then 1 else 0 : GenField n (ZMod 2)) * d =
    (∑ i, ∑ j, tourEntry (K := GenField n (ZMod 2)) (L.adj i j) * lagWt w i * lagWt w j *
      (w i + w j) * S i j * (w j ^ b * w i ^ a)) ^ 2 := by
  let _ := charP_genField_zmod2 n
  exact extended_test (genNodes_injective n (ZMod 2)) ha hb
    (momentVelocity n (2*a)) (momentVelocity n (2*b+1))
    (momentVelocity_act _ _) (momentVelocity_act _ _) L S

#print axioms generic_extended_test

open Harborth.Paper1
/-- The corresponding monomial test in exactly the coefficient convention used
in the local row argument. The indices b and a are reversed by the pairing. -/
theorem extended_monomial {u v : ℕ} (L : Tournament (Fin n))
    (f : BivPoly (GenField n (ZMod 2)) u v)
    (b : Fin (u+1)) (a : Fin (v+1)) (ha : 2*a.val ≤ n) (hb : 2*b.val+1 ≤ n) :
    let w := genNodes n (ZMod 2)
    let d := momentVelocity n (2*a.val) (phiTable L w (fun i j => evalBiv f (w i) (w j)))
    momentVelocity n (2*b.val+1) d + (if 2*b.val+1=n then 1 else 0 : GenField n (ZMod 2)) * d =
      rowTest L w f (monoBiv b a) ^ 2 := by
  let _ := charP_genField_zmod2 n
  dsimp only
  rw [generic_extended_test ha hb]
  simp only [rowTest,evalBiv_monoBiv,char2_sub_eq_add]

theorem phi_zero_tests {u v : ℕ} (L : Tournament (Fin n))
    (f : BivPoly (GenField n (ZMod 2)) u v)
    (zero : let w := genNodes n (ZMod 2)
            phiTable L w (fun i j => evalBiv f (w i) (w j)) = 0)
    (b : Fin (u+1)) (a : Fin (v+1)) (ha : 2*a.val ≤ n) (hb : 2*b.val+1 ≤ n) :
    rowTest L (genNodes n (ZMod 2)) f (monoBiv b a) = 0 := by
  have eq := extended_monomial L f b a ha hb
  dsimp only at zero eq
  rw [zero,map_zero,map_zero,mul_zero,add_zero] at eq
  exact sq_eq_zero_iff.mp eq.symm

#print axioms extended_monomial
#print axioms phi_zero_tests
end Harborth.Paper2
