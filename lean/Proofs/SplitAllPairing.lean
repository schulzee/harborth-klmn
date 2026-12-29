import SplitAllPole

/-! Card 142. Formula (7) supplies both pairing hypotheses directly. -/
namespace Harborth.SplitAll
open EvenStage Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {m n : ℕ}

private def bit (K : Type) [Field K] (b : Bool) : K := if b then 1 else 0

private lemma same (p q : Bool) : (if p=q then (1:K) else 0) = 1+bit K p+bit K q := by
  cases p <;> cases q <;> simp [bit,CharTwo.add_self_eq_zero]

def table (K : Type) [Field K] (B : Fin m → Bool) (C : Fin n → Bool) : Pairing K m n :=
  fun p i q j => entry K B C p q i j

lemma orth (B : Fin m → Bool) (C : Fin n → Bool) : orthogonal (table K B C) := by
  let R (p q : Fin m) := (if B p = B q then (1:K) else 0) *
    (1 + (if p > q then 1 else 0) + (if p=q ∧ B p then 1 else 0))
  let T (i j : Fin n) := (if C i = C j then (1:K) else 0) *
    ((if i > j then 1 else 0) + (if i=j ∧ C i then 1 else 0))
  let F (p i q) := R p q * (1+bit K (C i)) + (if p=q ∧ C i then 1 else 0)
  let G (p i j) := T i j * (1+bit K (B p)) + (if i=j ∧ B p then 1 else 0)
  let H (p q j) := R p q * bit K (C j)
  let I (i q j) := T i j * bit K (B q)
  have eq (p i q j) : table K B C p i q j = F p i q + G p i j + H p q j + I i q j := by
    unfold table entry F G H I R T
    rw [same,same]; ring
  intro A Z ha hz
  have v (p i) : (∑ q, ∑ j, table K B C p i q j * Z q j) =
      (∑ q, ∑ j, H p q j * Z q j) + (∑ q, ∑ j, I i q j * Z q j) := by
    have z : (∑ q, ∑ j, G p i j * Z q j) = 0 := by
      rw [sum_comm]
      simp only [← mul_sum,hz.2,mul_zero,sum_const_zero]
    simp only [eq,add_mul,sum_add_distrib,← mul_sum,hz.1,mul_zero,zero_add,z]
  unfold bil
  simp_rw [v]
  simp only [mul_add,sum_add_distrib,← sum_mul,ha.1,zero_mul,zero_add]
  rw [sum_comm]
  simp only [← sum_mul,ha.2,zero_mul,sum_const_zero]

lemma adjacency (B : Fin m → Bool) (C : Fin n → Bool) : Adjacency (table K B C) := by
  intro p i q j
  rw [CharTwo.sub_eq_add]
  by_cases e : p = q
  · subst q
    by_cases h : i = j
    · subst j; simp [CharTwo.add_self_eq_zero]
    rcases lt_or_gt_of_ne h with l|l <;>
      cases Bp : B p <;> cases Ci : C i <;> cases Cj : C j <;>
      simp [table,entry,Bp,Ci,Cj,h,Ne.symm h,l,l.not_gt,CharTwo.add_self_eq_zero]
  by_cases h : i = j
  · subst j
    rcases lt_or_gt_of_ne e with l|l <;>
      cases Bp : B p <;> cases Bq : B q <;> cases Ci : C i <;>
      simp [table,entry,Bp,Bq,Ci,e,Ne.symm e,l,l.not_gt,CharTwo.add_self_eq_zero]
  rcases lt_or_gt_of_ne h with l|l <;> rcases lt_or_gt_of_ne e with g|g <;>
    simp [table,entry,h,Ne.symm h,e,Ne.symm e,l,l.not_gt,g,g.not_gt,
      CharTwo.add_self_eq_zero,show B q = B p ↔ B p = B q from eq_comm,show C j = C i ↔ C i = C j from eq_comm]

theorem all_orders {a d L : ℕ}
    (D : Data (Joint (2*a+1) (2*d)) (2*a+1) (2*d))
    (hx : D.x = rows _ _) (hu : D.u = cols _ _)
    (ha : 2 ≤ a) (hd : 2 ≤ d) (pos : 0 < L) (la : L < a) (ld : L < d)
    {P : Pairing (Joint (2*a+1) (2*d)) (2*a+1) (2*d)} (hp : Path P)
    (B : Fin (2*a+1) → Bool) (C : Fin (2*d) → Bool) (split : D.matrix = table _ B C) :
    (D.along P).space a d L 1 = ⊥ := by
  let := Harborth.Paper2.charP_genField_zmod2 ((2*a+1)+2*d)
  apply Cluster.split_zero D hx hu ha hd pos la ld _ _ hp (B:=B) (C:=C)
  · intros; rw [split]; rfl
  · rw [split]; exact orth B C
  rw [split]; exact adjacency B C

#print axioms all_orders
end
end Harborth.SplitAll
