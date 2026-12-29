import Even47Offset
import Even47Regular
namespace Harborth.Even47
open Harborth.EvenStage.OrderOne.Shift
noncomputable section
variable {a d : ℕ}
set_option maxHeartbeats 1200000

theorem independent_nodes (a d : ℕ) :
    AlgebraicIndependent F (node (a:=a) (d:=d)) := by
  let φ := IsScalarTower.toAlgHom F (MvPolynomial (T a d ⊕ T a d) F) (K a d)
  rw [show node (a:=a) (d:=d) = φ ∘ MvPolynomial.X from rfl]
  have inj : Function.Injective φ := IsFractionRing.injective _ _
  exact (MvPolynomial.algebraicIndependent_X _ _).map' inj

theorem with_parameter {ι k L : Type} [Field k] [Field L] [Algebra F k]
    [Algebra F L] [Algebra k L] [IsScalarTower F k L]
    {x : ι → k} (hx : AlgebraicIndependent F x) (ε : L) (he : Transcendental k ε) :
    AlgebraicIndependent F (fun o : Option ι => o.elim ε (algebraMap k L ∘ x)) := by
  have ht : AlgebraicIndependent k (fun _ : Unit => ε) :=
    algebraicIndependent_unique_type_iff.mpr he
  let f : Option ι → Unit ⊕ ι := fun o => o.elim (.inl ()) Sum.inr
  have hi : Function.Injective f := by
    intro i j
    cases i <;> cases j <;> simp [f]
  have h := (AlgebraicIndependent.sumElim_comp hx ht).comp f hi
  convert h using 1
  funext i
  cases i <;> rfl

/-- In the residue field the second list consists of offsets, not labels. -/
def parameters (a d : ℕ) (o : Vars a d) : Fr (K a d) :=
  o.elim (inc Polynomial.X) (algebraMap (K a d) (Fr (K a d)) ∘ node)

theorem parameters_independent (a d : ℕ) :
    AlgebraicIndependent F (parameters a d) := by
  have h : Transcendental (K a d) (inc (Polynomial.X : Polynomial (K a d))) :=
    (transcendental_algebraMap_iff (IsFractionRing.injective
      (Polynomial (K a d)) (Fr (K a d)))).2 (Polynomial.transcendental_X _)
  exact with_parameter (independent_nodes a d) _ h

def transform (a d : ℕ) (i : T a d ⊕ T a d) : Fr (K a d) :=
  offset (parameters a d) (some i)

theorem transform_independent (a d : ℕ) :
    AlgebraicIndependent F (transform a d) :=
  (offset_independent (parameters_independent a d)).comp some (Option.some_injective _)

def extend (a d : ℕ) : K a d →+* Fr (K a d) :=
  IsFractionRing.lift (show Function.Injective
    (MvPolynomial.aeval (R:=F) (transform a d)).toRingHom from transform_independent a d)

theorem extend_node (i : T a d ⊕ T a d) : extend a d (node i) = transform a d i := by
  unfold extend node
  rw [IsFractionRing.lift_algebraMap]
  exact MvPolynomial.aeval_X _ _

#print axioms parameters_independent
#print axioms transform_independent
#print axioms extend_node
end
end Harborth.Even47
