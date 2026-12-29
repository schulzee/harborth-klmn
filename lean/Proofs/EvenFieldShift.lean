import EvenStageLast

/-! Card #202, Lemma 4. Translate the coefficients in either direction.
At X = 0 we recover the original inclusion on the polynomial ring.
This supplies injectivity before the passage to rational functions. -/
namespace Harborth.EvenStage.OrderOne
open Harborth.Paper2 Polynomial
noncomputable section

theorem field_shift (m n : ℕ) (col : Bool) :
    ∃ φ : Joint m n →+* FractionRing (Polynomial (Joint m n)),
      (∀ i, φ (rows m n i) = algebraMap (Joint m n)[X] _
        (C (rows m n i) + (if col then 0 else X))) ∧
      (∀ i, φ (cols m n i) = algebraMap (Joint m n)[X] _
        (C (cols m n i) + (if col then X else 0))) := by
  let K := Joint m n
  let A := MvPolynomial (Fin (m+n)) (ZMod 2)
  let x : Fin (m+n) → K[X] := Fin.addCases
    (fun i => C (rows m n i) + (if col then 0 else X))
    (fun j => C (cols m n j) + (if col then X else 0))
  let g : A →+* K[X] :=
    MvPolynomial.eval₂Hom (C.comp ((algebraMap A K).comp MvPolynomial.C)) x
  have atZero : (evalRingHom (0 : K)).comp g = algebraMap A K := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [g]
    · intro v
      induction v using Fin.addCases with
      | left i => cases col <;> simp [g,x,rows,genNodes,A,K]
      | right j => cases col <;> simp [g,x,cols,genNodes,A,K]
  have inj : Function.Injective g := by
    apply Function.Injective.of_comp (f:=evalRingHom (0 : K))
    change Function.Injective ((evalRingHom (0 : K)).comp g)
    rw [atZero]
    exact IsFractionRing.injective _ _
  let f := (algebraMap K[X] (FractionRing K[X])).comp g
  have hi : Function.Injective f :=
    (IsFractionRing.injective K[X] (FractionRing K[X])).comp inj
  have sx (i : Fin (m+n)) : g (MvPolynomial.X i) = x i := by simp [g,A]
  have node (i : Fin (m+n)) : (IsFractionRing.lift hi : K →+* FractionRing K[X])
      (genNodes (m+n) (ZMod 2) i) = algebraMap K[X] _ (x i) := by
    change (IsFractionRing.lift hi : K →+* FractionRing K[X])
      (algebraMap A K (MvPolynomial.X i)) = _
    rw [IsFractionRing.lift_algebraMap]
    simp only [f,RingHom.comp_apply,sx]
  refine ⟨IsFractionRing.lift hi,?_,?_⟩
  · intro i; simpa only [x,rows,cols,Fin.addCases_left] using node (Fin.castAdd n i)
  · intro i; simpa only [x,rows,cols,Fin.addCases_right] using node (Fin.natAdd m i)

#print axioms field_shift
end
end Harborth.EvenStage.OrderOne
