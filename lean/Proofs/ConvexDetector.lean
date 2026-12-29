import SevenDivideDetector
import EvenStageRowSquare

/-! The triangular tournament detector. The ordered responses on the
support of a symmetric form suffice, including widths above half-size. -/
namespace Harborth.BasePaper.Spoke.Convex
open Harborth.EvenStage Harborth.Paper1 Harborth.Paper2 Finset
noncomputable section
variable {K : Type} [Field K] {a d c n : ℕ}
set_option maxHeartbeats 1400000
variable [CharP K 2] {t : Fin (2*d) → K} (T : Tournament (Fin (2*d)))

lemma response_eq (f : Tri K (2*d)) (p q : ℕ) :
    EvenStage.response T t (Tri.value f) p q =
      SixColumn.evenResponse t (Seven.entry K T)
        (fun i j => Tri.value f (t i) (t j)) p q := by
  simp only [EvenStage.response,SixColumn.evenResponse,SixColumn.response,SixColumn.MM,
    SixColumn.M,Seven.entry,lagWt_eq_lagrangeWeight,SixColumn.wt,mul_sum,sum_mul,
    CharTwo.sub_eq_add]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

def Tests (t : Fin (2*d) → K) (c : ℕ) (f : Tri K (2*d)) :=
  ∀ p q : ℕ, p < c → q < c → p+q+2 ≤ 2*d → EvenStage.response T t (Tri.value f) p q = 0
lemma next_tests {f g : Tri K (2*d)}
    (z : Tests T t (c+1) f)
    (step : ∀ x y, Tri.value f x y = (x+y)*Tri.value g x y)
    (small : ∀ p q, p < d → q < d → EvenStage.response T t (Tri.value g) p q = 0) :
    Tests T t c g := by
  let W := EvenStage.response T t (Tri.value g)
  have move (p q : ℕ) (hp : p ≤ c) (hq : q ≤ c) (cap : p+q+2 ≤ 2*d) :
      W (p+1) q = W p (q+1) := by
    rw [← sub_eq_zero,CharTwo.sub_eq_add,← z p q (by omega) (by omega) cap]
    simp only [W,EvenStage.response,step,pow_succ,← sum_add_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  intro p q hp hq cap
  change W p q = 0
  induction p using Nat.strong_induction_on generalizing q with
  | h p ih =>
    by_cases big : d ≤ p
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show p ≠ 0 by omega)
      rw [move r q (by omega) (by omega) (by omega)]
      apply ih r (by omega) <;> omega
    clear ih
    induction q using Nat.strong_induction_on generalizing p with
    | h q ih =>
      by_cases large : d ≤ q
      · obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show q ≠ 0 by omega)
        rw [← move p r (by omega) (by omega) (by omega)]
        apply ih r (by omega) <;> omega
      exact small _ _ (by omega) (by omega)
theorem triangular (hd : 0 < d) (ht : Function.Injective t) (ind : SixColumn.Independent t)
    {f : Tri K (2*d)} (sy : Tri.Sym f) (cap : Tri.Bound f)
    (width : Tri.Width c f) (z : Tests T t c f) : f = 0 := by
  induction c generalizing f with
  | zero =>
    funext i j
    by_contra ne
    exact Nat.not_lt_zero _ (width i j ne).1
  | succ c ih =>
    by_cases small : c+1 ≤ d
    · apply Seven.quotient_zero ht ind T sy width (by omega)
      intro p q hp hq
      rw [← response_eq]
      exact z p q hp hq (by omega)
    have vel : Tri.Independent t := fun i => ind (fun j => if i = j then 1 else 0)
    have diag := Tri.alternating ht hd vel sy cap T
      (fun i hi => z _ _ (by omega) (by omega) (by omega))
    have dz := Tri.diagonal_coeff ht sy T diag
    obtain ⟨g,sg,bg,wg,step⟩ := Tri.divide sy cap width dz
    have sq : Tri.rowSq T t f = 0 := by
      have ub : Tri.Bound (Tri.upper f) := by
        intro i j ne
        exact cap i j (fun e => ne (by simp [Tri.upper,e]))
      rw [Tri.row_expansion ht sy cap ub (Tri.upper_eval sy dz)]
      refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
      by_cases h : f i j = 0
      · simp [Tri.upper,h]
      obtain ⟨hi,hj⟩ := width i j h
      rw [z _ _ hi hj (cap i j h),mul_zero]
    have eq : SixColumn.value t (fun i j => Seven.entry K T i j * t i *
        ((t i+t j)*Tri.value g (t i) (t j))^2) = 0 := by
      rw [← sq]
      simp only [SixColumn.value,SixColumn.wt,Tri.rowSq,Seven.entry,factor,step,
        lagWt_eq_lagrangeWeight,mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    have small' (p q : ℕ) (hp : p < d) (hq : q < d) :
        EvenStage.response T t (Tri.value g) p q = 0 := by
      rw [response_eq]
      exact SixColumn.square_response ht ind (Seven.entry_tour T) eq p q (by omega) (by omega)
    have zg := ih sg bg wg (next_tests T z step small')
    apply Seven.tri_zero ht
    intro i j
    rw [step,zg]
    simp [Tri.value]

#print axioms triangular
end
end Harborth.BasePaper.Spoke.Convex
