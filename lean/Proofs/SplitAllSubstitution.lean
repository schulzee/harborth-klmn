import SplitAllScale
/-! Theorem 5. Simultaneous pair collisions preserve algebraic independence.
The new variables use the old right labels as independent slopes. At η=1
the affine substitution is its own inverse in characteristic two. -/
namespace Harborth.SplitAll.Trace
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage OrderOne.Shift Polynomial Finset
noncomputable section

theorem substitution {n : ℕ} (S : Finset (Fin n)) (parent : Fin n → Fin n)
    (off : ∀ i ∈ S, parent i ∉ S) :
    ∃ φ : GenField n (ZMod 2) →+* Fr (GenField n (ZMod 2)), ∀ i,
      φ (genNodes n (ZMod 2) i) = inc (if i ∈ S then
        C (genNodes n (ZMod 2) (parent i)) + C (genNodes n (ZMod 2) i) * X
        else C (genNodes n (ZMod 2) i)) := by
  let K := GenField n (ZMod 2)
  let A := MvPolynomial (Fin n) (ZMod 2)
  let w := genNodes n (ZMod 2)
  let x : Fin n → K[X] := fun i => if i ∈ S then C (w (parent i)) + C (w i) * X else C (w i)
  let g : A →+* K[X] :=
    MvPolynomial.eval₂Hom (C.comp ((algebraMap A K).comp MvPolynomial.C)) x
  let y : Fin n → A := fun i => if i ∈ S then MvPolynomial.X (parent i) + MvPolynomial.X i
    else MvPolynomial.X i
  let f : A →+* A := MvPolynomial.eval₂Hom MvPolynomial.C y
  have inv : f.comp f = RingHom.id A := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [f,A]
    · intro i
      by_cases h : i ∈ S
      · simp [f,A,y,h,off i h,← add_assoc,CharTwo.add_self_eq_zero]
      simp [f,A,y,h]
  have fi : Function.Injective f := by
    apply Function.Injective.of_comp (f:=f)
    change Function.Injective (f.comp f)
    rw [inv];exact Function.injective_id
  have atOne : (evalRingHom (1 : K)).comp g = (algebraMap A K).comp f := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [g,f]
    · intro i
      by_cases h : i ∈ S <;> simp [g,f,x,y,h,w,genNodes,A,K]
  have inj : Function.Injective g := by
    apply Function.Injective.of_comp (f:=evalRingHom (1 : K))
    change Function.Injective ((evalRingHom (1 : K)).comp g)
    rw [atOne]
    exact (IsFractionRing.injective A K).comp fi
  let z := (algebraMap K[X] (FractionRing K[X])).comp g
  have hi : Function.Injective z := (IsFractionRing.injective K[X] (FractionRing K[X])).comp inj
  refine ⟨IsFractionRing.lift hi,fun i => ?_⟩
  change (IsFractionRing.lift hi : K →+* FractionRing K[X]) (algebraMap A K (MvPolynomial.X i)) =
    algebraMap K[X] _ (x i)
  rw [IsFractionRing.lift_algebraMap]
  simp [z,g,A]
#print axioms substitution
end
end Harborth.SplitAll.Trace
