import Even47CopySegments

/-! Count local crossings of the two pure types and the mixed type. -/
namespace Harborth.Even47.Copy
open Finset Harborth.MainConjecture
open scoped Classical
noncomputable section
variable {l m t : ℕ}

lemma twice_choose (n : ℕ) : 2*n.choose 2 + n = n*n := by
  rw [Nat.choose_two_right,← sum_range_id, mul_comm 2, sum_range_id_mul_two]
  cases n with
  | zero => rfl
  | succ k => rw [Nat.succ_sub_one]; ring

lemma triangle (t : ℕ) : (∑ a : Fin t, ∑ b : Fin t, if a < b then 1 else 0) = t.choose 2 := by
  let f := fun a b : Fin t => if a < b then 1 else 0
  have e (a b : Fin t) : f a b + f b a + (if a = b then 1 else 0) = 1 := by
    unfold f
    split_ifs <;> omega
  have s := sum_congr (s₁:=univ) rfl fun a _ =>
    sum_congr (s₁:=univ) rfl fun b _ => e a b
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,if_true,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul,mul_one] at s
  have h : (∑ a, ∑ b, f b a) = ∑ a, ∑ b, f a b := sum_comm
  rw [h] at s
  change (∑ a, ∑ b, f a b) = _
  have := twice_choose t
  omega

namespace Layout
variable (L : Layout l m)
def cell (p q : Port l m) (a b : Fin t) := if L.Hit a b p q then 1 else 0
def both (p q : Port l m) : ℕ := if L.top p ↔ L.top q then 1 else 0

theorem port_pair (t : ℕ) (p q : Port l m) :
    (∑ a : Fin t, ∑ b, L.cell p q a b) =
      t.choose 2 * (if p = q then 0 else L.both p q) := by
  by_cases h : L.top p ↔ L.top q
  · by_cases e : p = q
    · subst q; simp [cell,Hit]
    have ne : L.slot p ≠ L.slot q := fun he => e (L.slot_inj h he)
    rcases lt_or_gt_of_ne ne with u|u
    · simp only [cell,Hit,h,u,u.not_gt,e,both,if_false,if_true,true_and,and_true,and_false,
        false_or,mul_one]
      rw [sum_comm]
      exact triangle t
    simp only [cell,Hit,h,u,u.not_gt,e,both,if_false,if_true,true_and,and_true,and_false,
      or_false,mul_one]
    exact triangle t
  simp [cell,Hit,h,both]

def topSet {n : ℕ} (f : Fin n → Port l m) := univ.filter (fun i => L.top (f i))

theorem total_both {n k : ℕ} (f : Fin n → Port l m) (g : Fin k → Port l m) :
    (∑ i, ∑ j, L.both (f i) (g j)) =
      (L.topSet f).card * (L.topSet g).card + (n-(L.topSet f).card)*(k-(L.topSet g).card) := by
  let v := fun p : Port l m => if L.top p then 1 else 0
  let w := fun p : Port l m => if L.top p then 0 else 1
  have eq (p q : Port l m) : L.both p q = v p*v q + w p*w q := by
    by_cases a : L.top p <;> by_cases b : L.top q <;> simp [both,v,w,a,b]
  have sums {r : ℕ} (h : Fin r → Port l m) :
      (∑ i, v (h i)) = (L.topSet h).card ∧ (∑ i, w (h i)) = r-(L.topSet h).card := by
    have a : (∑ i, v (h i)) = (L.topSet h).card := by simp only [v,topSet,card_filter]
    have s : (∑ i, v (h i)) + (∑ i, w (h i)) = r := by
      rw [← sum_add_distrib]
      have u (i) : v (h i) + w (h i) = 1 := by unfold v w; split <;> rfl
      simp [u]
    exact ⟨a,by omega⟩
  simp only [eq,sum_add_distrib,← mul_sum,← sum_mul,(sums f).1,(sums f).2,(sums g).1,(sums g).2]

theorem pure {n : ℕ} (f : Fin n → Port l m) (inj : Function.Injective f)
    (h : (L.topSet f).card.choose 2 + (n-(L.topSet f).card).choose 2 = z n) (t : ℕ) :
    (∑ i, ∑ j, ∑ a : Fin t, ∑ b, L.cell (f i) (f j) a b) = 2*(t.choose 2*z n) := by
  have eq (i j) : (if f i = f j then 0 else L.both (f i) (f j)) +
      (if i = j then 1 else 0) = L.both (f i) (f j) := by
    by_cases e : i = j <;> simp [inj.eq_iff,e,both]
  have s := sum_congr (s₁:=univ) rfl fun i _ =>
    sum_congr (s₁:=univ) rfl fun j _ => eq i j
  simp only [sum_add_distrib,sum_ite_eq,mem_univ,if_true,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul,mul_one,total_both] at s
  have le : (L.topSet f).card ≤ n := by simpa using card_le_univ (L.topSet f)
  have e : (∑ i, ∑ j, if f i = f j then 0 else L.both (f i) (f j)) = 2*z n := by
    have := twice_choose (L.topSet f).card
    have := twice_choose (n-(L.topSet f).card)
    omega
  simp only [port_pair,← mul_sum,e]
  ring

theorem mixed (t : ℕ) :
    (∑ i : Fin l, ∑ j : Fin m, ∑ a : Fin t, ∑ b, L.cell (.inl i) (.inr j) a b)
      = t.choose 2*(l*m/2) := by
  simp only [port_pair,Sum.inl_ne_inr,if_false,← mul_sum]
  rw [L.total_both Sum.inl Sum.inr]
  exact congrArg (t.choose 2 * ·) L.balanced.mixed

#print axioms pure
#print axioms mixed
end Layout
end
end Harborth.Even47.Copy
