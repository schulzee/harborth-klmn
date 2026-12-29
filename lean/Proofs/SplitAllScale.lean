import SplitAllMultiplicity
import SplitAllPrepare
namespace Harborth.EvenStage.Cluster
open Harborth.Paper1 Harborth.Paper2 OrderOne.Shift Polynomial Finset
noncomputable section
theorem field_scale (m n : ℕ) (S : Finset (Fin m)) (T : Finset (Fin n)) :
    ∃ φ : Joint m n →+* FractionRing (Polynomial (Joint m n)),
      (∀ i, φ (rows m n i) = algebraMap (Joint m n)[X] _
        (C (rows m n i) * (if i ∈ S then X else 1))) ∧
      (∀ i, φ (cols m n i) = algebraMap (Joint m n)[X] _
        (C (cols m n i) * (if i ∈ T then X else 1))) := by
  let K := Joint m n
  let A := MvPolynomial (Fin (m+n)) (ZMod 2)
  let x : Fin (m+n) → K[X] := Fin.addCases
    (fun i => C (rows m n i) * (if i ∈ S then X else 1))
    (fun j => C (cols m n j) * (if j ∈ T then X else 1))
  let g : A →+* K[X] :=
    MvPolynomial.eval₂Hom (C.comp ((algebraMap A K).comp MvPolynomial.C)) x
  have atOne : (evalRingHom (1 : K)).comp g = algebraMap A K := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [g]
    · intro v
      induction v using Fin.addCases with
      | left i => by_cases e : i ∈ S <;> simp [g,x,rows,genNodes,A,K,e]
      | right j => by_cases e : j ∈ T <;> simp [g,x,cols,genNodes,A,K,e]
  have inj : Function.Injective g := by
    apply Function.Injective.of_comp (f:=evalRingHom (1 : K))
    change Function.Injective ((evalRingHom (1 : K)).comp g)
    rw [atOne]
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


#print axioms field_scale
end
end Harborth.EvenStage.Cluster
