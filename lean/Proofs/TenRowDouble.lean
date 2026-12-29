import NineWeightDetector

namespace Harborth.EvenStage.Ten
open Harborth.Paper1 Harborth.Paper2 Harborth.BasePaper.Spoke.Seven Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {D : Data K 9 10} {J : Arr K}
set_option maxHeartbeats 1200000

lemma row_double {u : Fin 10 → K} (hu : Function.Injective u) (ind : SixColumn.Independent u)
    (T : Tournament Col) {L F : K → K → K}
    (h : Tri.Quot 10 5 L) (hf : ∀ x y, L x y = (x+y)*F x y)
    (z : ∀ p ≤ 4, response T u F p p = 0) :
    ∃ Q : Tri K 10, Tri.Sym Q ∧ Tri.Bound Q ∧ Tri.Width 4 Q ∧
      ∀ x y, L x y = (x+y)^2 * Tri.value Q x y := by
  obtain ⟨f,s,b,w,e⟩ := h
  have diag (p : ℕ) (hp : p < 5) : response T u (Tri.value f) p p = 0 := by
    rw [← z p (by omega)]
    simp only [response,CharTwo.sub_eq_add,mul_assoc]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [← mul_assoc (u i + u j),← e,hf,mul_assoc]
  have d := Tri.alternating (d:=5) hu (by decide) (fun i =>
    ind (fun j => if i=j then 1 else 0)) s b T diag
  obtain ⟨Q,sq,bq,wq,eq⟩ := Tri.divide (b:=4) s b w (Tri.diagonal_coeff hu s T d)
  exact ⟨Q,sq,bq,wq,fun x y => by rw [e,eq,pow_two,mul_assoc]⟩


#print axioms row_double
end
end Harborth.EvenStage.Ten
