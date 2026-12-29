import EvenStageOrderOne

/-! Card 202, §4. Evaluate the path functional when the first row
power is cyclic. The v-mask disappears and the horizontal mask sees
only the leading column coefficient at r=d-1. -/
namespace Harborth.EvenStage.OrderOne
open Harborth.Paper1 Harborth.Paper2 Polynomial
noncomputable section
variable {K : Type} [Field K] {a d N : ℕ}

abbrev Vertical (K : Type) (a d : ℕ) := Fin (2*d) → Fin (2*a) → Fin (2*d) → K

def lifted (x : Fin (2*a) → K) (u : Fin (2*d) → K)
    (P : Mask K a d) (V : Vertical K a d) (W : Func K) : EdgeArray K (2*a) (2*d) :=
  fun b c i j => (P b c j + V i c j) * W (u i) (x b) (u j) (x c)

def tests (x : Fin (2*a) → K) (u : Fin (2*d) → K)
    (P : Mask K a d) (V : Vertical K a d) (W : Func K) :=
  rawF x u (lifted x u P V W)

structure Bounds (N : ℕ) (A : Strip K a d) (W : Func K) : Prop where
  row : ∀ u v y, ∃ f : K[X], f.natDegree + N ≤ a ∧ ∀ s, f.eval s = W u s v y
  col : ∀ s v y, ∃ f : K[X], f.natDegree ≤ d ∧ f.coeff d = stripValue A s v y ∧
    ∀ u, f.eval u = W u s v y
  support : ∀ q e h, A q e h ≠ 0 → q.val+2 ≤ d ∧ e.val+2 ≤ a ∧ h.val+3 ≤ a

lemma first_sum {x : Fin (2*a) → K} (hx : Function.Injective x)
    (P : Mask K a d) (V : Vertical K a d) (u : Fin (2*d) → K)
    {A : Strip K a d} {W : Func K} (B : Bounds N A W)
    (r t k l : ℕ) (hk : k+2 ≤ a+N) :
    tests x u P V W r t k l =
      ∑ b, ∑ c, ∑ j, powerWeight x b c k l * lagWt u j * u j ^ t * P b c j *
        ∑ i, lagWt u i * u i ^ r * W (u i) (x b) (u j) (x c) := by
  let C (b c : Fin (2*a)) (i j : Fin (2*d)) :=
    powerWeight u i j r t * (powerWeight x b c k l * (V i c j * W (u i) (x b) (u j) (x c)))
  have z : (∑ b, ∑ c, ∑ i, ∑ j, C b c i j) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    obtain ⟨f,hf,h⟩ := B.row (u i) (u j) (x c)
    have deg : (f * X^k).natDegree ≤ 2*a-2 :=
      natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)
    have e := sum_lagrange_eq_zero hx (by omega) deg
    rw [← mul_zero (powerWeight u i j r t * lagWt x c * x c ^ l * V i c j),← e]
    simp only [Finset.mul_sum,eval_mul,eval_X,eval_pow,h,C,powerWeight,lagWt_eq_lagrangeWeight]
    exact Finset.sum_congr rfl fun b _ => by ring
  simp only [tests,rawF,lifted,add_mul,mul_add,Finset.sum_add_distrib]
  rw [z,add_zero]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by unfold powerWeight; ring

lemma cyclic_sum {x : Fin (2*a) → K} (hx : Function.Injective x)
    {u : Fin (2*d) → K} (hu : Function.Injective u) (P : Mask K a d) (V : Vertical K a d)
    {A : Strip K a d} {W : Func K} (B : Bounds N A W)
    (r t k l : ℕ) (hr : r+2 ≤ d) (hk : k+2 ≤ a+N) :
    tests x u P V W r t k l = 0 := by
  rw [first_sum hx P V u B r t k l hk]
  refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun c _ =>
    Finset.sum_eq_zero fun j _ => ?_
  obtain ⟨f,hf,_,h⟩ := B.col (x b) (u j) (x c)
  apply mul_eq_zero_of_right
  have deg : (X^r * f).natDegree ≤ 2*d-2 :=
    natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)
  simpa only [eval_mul,eval_X,eval_pow,h,lagWt_eq_lagrangeWeight,mul_assoc] using
    sum_lagrange_eq_zero hu (by omega) deg

lemma top_sum {x : Fin (2*a) → K} (hx : Function.Injective x)
    {u : Fin (2*d) → K} (hu : Function.Injective u) (hd : 2 ≤ d)
    (P : Mask K a d) (V : Vertical K a d) {A : Strip K a d} {W : Func K}
    (B : Bounds N A W) (t k l : ℕ) (hk : k+2 ≤ a+N) :
    tests x u P V W (d-1) t k (l+1) = H x u (masked x u P A) t k l := by
  rw [first_sum hx P V u B _ _ _ _ hk]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨f,hf,lead,h⟩ := B.col (x b) (u j) (x c)
  have deg : (f * X^(d-1)).natDegree ≤ 2*d-1 :=
    natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)
  have e := coeff_top_eq_sum_lagrange hu (by omega) deg
  rw [show 2*d-1=d+(d-1) by omega,coeff_mul_X_pow,lead] at e
  have z : (∑ i, lagWt u i * u i ^ (d-1) * W (u i) (x b) (u j) (x c)) =
      stripValue A (x b) (u j) (x c) := by
    rw [e]
    simp only [eval_mul,eval_pow,eval_X,h,lagWt_eq_lagrangeWeight]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [z]
  unfold powerWeight factor masked
  ring

theorem strip_tests {x : Fin (2*a) → K} (hx : Function.Injective x)
    {u : Fin (2*d) → K} (hu : Function.Injective u) (hd : 2 ≤ d)
    (P : Mask K a d) (V : Vertical K a d) {A : Strip K a d} {W : Func K}
    (B : Bounds N A W) : StripTests x u P A (tests x u P V W) := by
  intro q e h ne
  obtain ⟨hq,he,hh⟩ := B.support q e h ne
  exact ⟨hq,he,hh,top_sum hx hu hd P V B _ _ _ (by omega),
    cyclic_sum hx hu P V B _ _ _ _ hq (by omega)⟩

#print axioms strip_tests
end
end Harborth.EvenStage.OrderOne

