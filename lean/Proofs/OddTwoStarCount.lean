import OddTwoStarStrip
namespace Harborth.EvenStage.OddTwo.Star
open Harborth.EvenScalar
noncomputable section
variable {K : Type} [Field K] {n a d : ℕ}

lemma clear_strip {x : Fin n → K} (hx : Function.Injective x) {S : Finset (Fin n)}
    {f : K → K → K → K} {b : ℕ} (deg : ∀ u v, Deg b (fun t => f u t v))
    (nodes : ∀ j ∈ S, ∀ s y, f s (x j) y = 0) (many : b < S.card) : f = 0 := by
  funext u t v
  obtain ⟨P,cap,h⟩ := deg u v
  have e := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P
    (hx.comp (Subtype.val_injective (p := fun i => i ∈ S)))
    (fun i => (h _).trans (nodes i.val i.property u v)) (by simp; omega)
  exact (h t).symm.trans (by rw [e,Polynomial.eval_zero]; rfl)

variable [CharP K 2] (D : Data K (2*a+1) (2*d)) (r : Fin (2*a+1)) (c : Fin (2*d))
    (J : Arr K a d) (fit : Fits (D.along (root r c)) J) (ha : 3 ≤ a) (hd : 3 ≤ d)
    {S : Finset (Fin (2*d))} (g : D.FreeGauge S) (hc : c ∈ S)
    (small : S.card ≤ d) (ord : Ordered (fun p q => D.matrix p c q c))
include fit ha hd g hc small ord

theorem top_clear (many : d-2 ≤ S.card) : top J = 0 :=
  clear_strip D.hu (top_box fit).middle (top_strip D r c J fit ha hd g hc small ord) (by omega)

theorem mid_clear (many : d-1 ≤ S.card) : mid J = 0 :=
  clear_strip D.hu (mid_box fit).middle (col_strip D r c J fit ha hd g hc small ord) (by omega)

#print axioms top_clear
#print axioms mid_clear
end
end Harborth.EvenStage.OddTwo.Star
