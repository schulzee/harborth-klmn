import EvenStageSuccessor

/-! Card 202, Theorem A, reduction to the degree data, original keys
and initial-square identities of the exact divisions. The input contains
neither a divided-column quotient nor a detector or moment test. -/
namespace Harborth.EvenStage.OrderOne
open Harborth.Paper1 Harborth.Paper2 Harborth.Two Tri Polynomial
noncomputable section
variable {K : Type} [Field K] {a d r s N : ℕ}

def Input (N : ℕ) (T : Fin (2*a) → Tournament (Fin (2*d))) (x : Fin (2*a) → K)
    (u : Fin (2*d) → K) (J : Table K r s) :=
  (∀ i j, ((J i j).eval X).natDegree < 2*a) ∧ Start 1 x d J ∧
  ∃ (P : Mask K a d) (V : Vertical K a d) (W : ℕ → Func K) (A : ℕ → Strip K a d),
    (∀ b c i, P b c i ^ 2 = P b c i) ∧ Steps N W ∧ (∀ i ≤ N, Bounds i (A i) (W i)) ∧
    InitialKeys a d (tests x u P V (W 0)) ∧ Squares N W T x u P V ∧
    ∀ b v y, W N v (x b) y (x b) = evalBiv (row J (x b)) v y

theorem input_stage [CharP K 2] [Infinite K] (hd : 2 ≤ d)
    {x : Fin (2*a) → K} (hx : Function.Injective x) {u : Fin (2*d) → K}
    (hu : Function.Injective u) (axes : ∀ k l p q, Axis x u k l × Axis u x p q)
    {T : Fin (2*a) → Tournament (Fin (2*d))} {J : Table K r s}
    (h : Input N T x u J) : Stage N T x u J := by
  obtain ⟨deg,start,P,V,W,A,bin,steps,bounds,keys,sq,eval⟩ := h
  refine ⟨deg,start,fun i => tests x u P V (W i),A N,P,low_tests hx hu bounds steps keys,
    bin,strip_tests hx hu hd P V (bounds N le_rfl),?_⟩
  intro f layer
  have hW (b v y) : W N v (x b) y (x b) = (v-y) * value (f b) v y := by
    rw [eval,layer.2.2.2,pow_one]
  constructor
  · exact strip_top hd (bounds N le_rfl) (by simpa using layer.2.2.1) hW
  · have tier : tierZero a d (tests x u P V (W 0)) := by
      intro k hk l hl r hr t ht
      exact keys 0 (by omega) r t k l hr ht hk hl
    have idn := identities hx hu axes steps sq tier N le_rfl
    have eq : restricted T x u (W N) = liftedRow T u (fun b => value (f b)) := by
      funext b i j
      simp only [restricted,liftedRow,hW,mul_assoc]
    rw [eq] at idn
    intro p hp q hq k hk l hl ht
    rw [← rawZ_eq]
    exact idn p hp q hq k hk l hl ht

theorem reduce_to_squares (ha : 2 ≤ a) (hd : 2 ≤ d)
    (T : Fin (2*a) → Tournament (Fin (2*d))) (J : Table (Joint (2*a) (2*d)) r s)
    (stages : ∀ i : ℕ, ∀ P : Table (Joint (2*a) (2*d)) r s,
      (∀ f g, J f g = (X - C X)^i * P f g) →
      P ≠ 0 → Input i T (rows _ _) (cols _ _) P) :
    J = 0 := by
  let _ := charP_genField_zmod2 (2*a+2*d)
  have : Nonempty (Fin (2*a+2*d)) := ⟨⟨0,by omega⟩⟩
  have : Infinite (Joint (2*a) (2*d)) := Infinite.of_injective _
    (IsFractionRing.injective (MvPolynomial (Fin (2*a+2*d)) (ZMod 2)) (Joint (2*a) (2*d)))
  have hx : Function.Injective (rows (2*a) (2*d)) :=
    (genNodes_injective _ (ZMod 2)).comp (Fin.castAdd_injective _ _)
  have hu : Function.Injective (cols (2*a) (2*d)) :=
    (genNodes_injective _ (ZMod 2)).comp (Fin.natAdd_injective _ _)
  apply order_one_reduction ha hd T J
  exact fun i P h ne => input_stage hd hx hu (genericAxes _ _) (stages i P h ne)

#print axioms reduce_to_squares
end
end Harborth.EvenStage.OrderOne

