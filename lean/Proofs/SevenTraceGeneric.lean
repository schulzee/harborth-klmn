import SpokeEvenPairing
import SpokeNoPole
import SevenTraceDefs

/-! Independent infinitesimal variation of the three original families
of labels, via a dual-number substitution in the joint field. -/
namespace Harborth.BasePaper.Spoke
open TrivSqZeroExt Harborth.Paper2 Harborth.Upper Pencil
noncomputable section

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

theorem label_velocity {l m n : ℕ} (v : V l m n → Field3 l m n) :
    ∃ D : Velocity (Field3 l m n), ∀ i, D (Pencil.gen i) = v i := by
  let A := Ring3 l m n
  let K := Field3 l m n
  let π := (fstHom K K K).toRingHom
  let g : A →+* TrivSqZeroExt K K := MvPolynomial.eval₂Hom
    ((inlHom K K).comp ((algebraMap A K).comp (MvPolynomial.C : ZMod 2 →+* A)))
    (fun i => inl (Pencil.gen i) + inr (v i))
  have hπ : π.comp g = algebraMap A K := by
    apply MvPolynomial.ringHom_ext
    · intro r; rw [RingHom.comp_apply]; unfold g; rw [MvPolynomial.eval₂Hom_C]; rfl
    · intro i; rw [RingHom.comp_apply]; unfold g; rw [MvPolynomial.eval₂Hom_X']; simp [π, Pencil.gen]; rfl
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

theorem grid_independent {a d h : ℕ} (D : TripArc.Stars (2*a+1) (2*d) (2*h+1)) :
    (evenData D (grid a d h).s (grid a d h).t (grid a d h).hs (grid a d h).ht).JointIndependent := by
  intro v w
  obtain ⟨δ,e⟩ := label_velocity (l:=2*a+1) (m:=2*d) (n:=2*h+1) (Sum.elim v (Sum.elim w 0))
  exact ⟨δ, fun i => e (.inl i), fun j => e (.inr (.inl j))⟩

#print axioms grid_independent
end
end Harborth.BasePaper.Spoke
