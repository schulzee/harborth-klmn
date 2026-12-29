import EightWeightDetector
import EightDefs
namespace Harborth.EvenStage.Eight
open Harborth.Paper1 Harborth.Paper2 Polynomial Finset
noncomputable section
variable {K : Type} [Field K] {m : ℕ}
set_option maxHeartbeats 1600000
open Harborth.BasePaper.Spoke.Seven Harborth.ParallelSmallOdd

lemma two_roots (D : Data K (2*m+1) 8) (T : Finset (Fin 8)) (ht : T.card ≤ 5)
    (P : Poly K m) (z : ∀ i ∉ T, ∀ y, value P (D.u i) y = 0) : P = 0 := by
  have h : 2 ≤ (Tᶜ : Finset (Fin 8)).card := by
    rw [Finset.card_compl,Fintype.card_fin]
    omega
  let e := (Tᶜ : Finset (Fin 8)).equivFin.symm
  let ι := fun i : Fin 2 => (e (Fin.castLE h i)).val
  have inj : Function.Injective ι :=
    Subtype.val_injective.comp (e.injective.comp (Fin.castLE_injective h))
  have out (i : Fin 2) : ι i ∉ T := mem_compl.mp (e (Fin.castLE h i)).property
  funext i j
  refine series_inj D.hx (show m-2 ≤ 2*m+1 by omega) (c:=P i) ?_ j
  intro a
  refine series_inj (D.hu.comp inj) le_rfl (c:=fun b => series (P b) (D.x a)) ?_ i
  intro k
  rw [← z (ι k) (out k) (D.x a)]
  simp only [series,value,Function.comp_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem weighted_roots [CharP K 2] (D : Data K (2*m+1) 8) (ind : D.JointIndependent)
    (T : Finset (Fin 8)) (ht : T.card ≤ 5) (P : Poly K m) (J : Arr K m)
    (top : ∀ u v y, (∑ a, lagrangeWeight D.x a * D.x a ^ (m-1) * eval J u (D.x a) v y) =
      strip J (m+1) u v y)
    (coef : ∀ u v y, strip J (m+1) u v y = u^2 * value P u y)
    (R : Fin 8 → Tournament (Fin (2*m+1))) (Q : Fin 8 → Tri K (2*m+1))
    (hq : ∀ i ∉ T, Tri.Sym (Q i) ∧ Tri.Width m (Q i))
    (factor : ∀ i ∉ T, ∀ s y, eval J (D.u i) s (D.u i) y = (s+y)^2 * Tri.value (Q i) s y)
    (eq : ∑ i, weight D.u T i * localSq D.x (R i) (Q i) = 0) : P = 0 := by
  have z := weighted_zero D ind T R Q hq eq
  apply two_roots D T ht
  intro i hi y
  have nz : D.u i ≠ 0 := by
    obtain ⟨δ,h⟩ := joint_columns ind (fun _ => 1)
    intro e
    have he := h i
    simp [e] at he
  apply mul_left_cancel₀ (pow_ne_zero 2 nz)
  rw [mul_zero,← coef _ (D.u i),← top]
  simp [factor i hi,z i hi,Tri.value]

#print axioms weighted_roots
end
end Harborth.EvenStage.Eight
