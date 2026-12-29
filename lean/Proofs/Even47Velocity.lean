import Even47Table

/-! Generalize DetectorGeneric.generic_velocity to arbitrary index types, so the
same construction applies with or without the auxiliary offset variables. -/
namespace Harborth.Even47
open TrivSqZeroExt
noncomputable section
abbrev Velocity (k : Type) [Field k] := Derivation ℤ k k
abbrev Rat (ι : Type) := FractionRing (MvPolynomial ι (ZMod 2))
def variableNode {ι : Type} (i : ι) : Rat ι :=
  algebraMap (MvPolynomial ι (ZMod 2)) (Rat ι) (MvPolynomial.X i)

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
theorem velocity {ι : Type} (v : ι → Rat ι) :
    ∃ D : Velocity (Rat ι),
      ∀ i, D (variableNode i) = v i := by
  let A := MvPolynomial ι (ZMod 2)
  let K := Rat ι
  let π := (fstHom K K K).toRingHom
  let g : A →+* TrivSqZeroExt K K := MvPolynomial.eval₂Hom
    ((inlHom K K).comp ((algebraMap A K).comp (MvPolynomial.C : ZMod 2 →+* A)))
    (fun i => inl (variableNode i) + inr (v i))
  have hπ : π.comp g = algebraMap A K := by
    apply MvPolynomial.ringHom_ext
    · intro r; rw [RingHom.comp_apply]; unfold g; rw [MvPolynomial.eval₂Hom_C]; rfl
    · intro i; rw [RingHom.comp_apply]; unfold g; rw [MvPolynomial.eval₂Hom_X']; simp [π, variableNode]; rfl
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


/-- Vary exactly the selected list. All other generators remain fixed. -/
theorem list_velocity {ι α : Type} [Fintype α] [DecidableEq α]
    (e : α ↪ ι) (h : ℕ) :
    ∃ D : Velocity (Rat ι),
      (∀ i, D (variableNode (e i)) =
        weight (variableNode ∘ e) i * variableNode (e i) ^ h) ∧
      ∀ j ∉ Set.range e, D (variableNode j) = 0 := by
  classical
  let v := fun i => weight (variableNode ∘ e) i * variableNode (e i) ^ h
  obtain ⟨D,hD⟩ := velocity (Function.extend e v (fun _ => 0))
  refine ⟨D,fun i => ?_,fun j hj => ?_⟩
  · rw [hD, e.injective.extend_apply]
  · rw [hD, Function.extend_apply' _ _ _ hj]

#print axioms list_velocity
end
end Harborth.Even47
