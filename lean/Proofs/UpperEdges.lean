import Upper

/-! Independent verification that the block formula counts all edge pairs. -/
namespace Harborth.Upper
noncomputable section
open Harborth.MainConjecture

variable {l m n : ℕ}

lemma bit_swap (p q r s : Point) : bit p q r s = bit r s p q := by
  by_cases h : Cross p q r s
  · have h' : Cross r s p q := And.symm h
    simp [bit,h,h']
  · have h' : ¬ Cross r s p q := fun e => h (And.symm e)
    simp [bit,h,h']

lemma bit_rev (p q r s : Point) : bit p q r s = bit p q s r := by
  have same : Cross p q r s ↔ Cross p q s r := by
    have e (x) : det s r x = -det r s x := by unfold det; ring
    unfold Cross
    rw [e,e,neg_mul_neg]; simp [mul_comm]
  by_cases h : Cross p q r s
  · simp [bit,h,same.mp h]
  · simp [bit,h,mt same.mpr h]

lemma share_first (p q r : Point) : bit p q p r = 0 := by
  simp [bit,Cross,det]

lemma share_last (p q r : Point) : bit p q r q = 0 := by
  simp [bit,Cross,det,mul_comm]

lemma split_pairs (f : Fin l → Fin l → ℕ) (h : ∀ i, f i i = 0) :
    (∑ i, ∑ j, f i j) =
    ∑ p ∈ (Finset.univ : Finset (Fin l × Fin l)).filter (fun p => p.1 < p.2),
      (f p.1 p.2 + f p.2 p.1) := by
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have e : (∑ i, ∑ j, f i j) = ∑ i, ∑ j,
      ((if i < j then f i j else 0) + (if j < i then f i j else 0)) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rcases lt_trichotomy i j with a|rfl|a
    · simp [a,not_lt.mpr a.le]
    · simp [h]
    · simp [a,not_lt.mpr a.le]
  rw [e]
  simp only [ite_add_zero, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]

def pairs {I J : Type} [Fintype I] [Fintype J]
    (a : I → Point × Point) (b : J → Point × Point) : ℕ :=
  ∑ i, ∑ j, bit (a i).1 (a i).2 (b j).1 (b j).2

lemma pairs_symm {I J : Type} [Fintype I] [Fintype J]
    (a : I → Point × Point) (b : J → Point × Point) : pairs a b = pairs b a := by
  unfold pairs
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => bit_swap _ _ _ _

def join (a : Fin l → Point) (b : Fin m → Point) (p : Fin l × Fin m) := (a p.1,b p.2)

lemma repeated (a : Fin l → Point) (b : Fin m → Point) (c : Fin n → Point) :
    pairs (join a b) (join a c) = block₃ a b c := by
  simp only [pairs, join,Fintype.sum_prod_type,block₃]
  have eq (i : Fin l) : (∑ j, ∑ k, ∑ t, bit (a i) (b j) (a k) (c t)) =
      ∑ k, ∑ j, ∑ t, bit (a i) (b j) (a k) (c t) := Finset.sum_comm
  simp_rw [eq]
  rw [split_pairs (fun i k => ∑ j, ∑ t, bit (a i) (b j) (a k) (c t)) (by simp [share_first])]
  simp only [Finset.sum_add_distrib]

lemma mixed (a : Fin l → Point) (b : Fin m → Point) (c : Fin n → Point) :
    pairs (join a b) (join c a) = block₃ a b c := by
  rw [← repeated]
  simp only [pairs,join,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => bit_rev _ _ _ _

lemma double (a : Fin l → Point) (b : Fin m → Point) :
    pairs (join a b) (join a b) = 2 * block₂ a b := by
  rw [repeated]
  unfold block₂ block₃
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Fintype.sum_prod_type]
  rw [split_pairs (fun j k => bit (a p.1) (b j) (a p.2) (b k) + bit (a p.2) (b j) (a p.1) (b k))
    (by simp [share_last]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [bit_swap (a p.2) (b q.1), bit_swap (a p.2) (b q.2)]
  ring

abbrev Edge (l m n : ℕ) := (Fin l × Fin m) ⊕ (Fin m × Fin n) ⊕ (Fin n × Fin l)

/-- Each edge carries the cyclic orientation of its two parts. -/
def ends : Edge l m n → V l m n × V l m n
  | .inl (i,j) => (.inl i,.inr (.inl j))
  | .inr (.inl (j,k)) => (.inr (.inl j),.inr (.inr k))
  | .inr (.inr (k,i)) => (.inr (.inr k),.inl i)

def segment (f : Place l m n) (e : Edge l m n) : Point × Point :=
  (f (ends e).1, f (ends e).2)

theorem ordered_count (f : Place l m n) :
    pairs (segment f) (segment f) = 2 * count f := by
  let a := fun i => f (.inl i)
  let b := fun j => f (.inr (.inl j))
  let c := fun k => f (.inr (.inr k))
  let A := join a b
  let B := join b c
  let C := join c a
  have expand : pairs (segment f) (segment f) =
      (pairs A A + (pairs B A + pairs C A)) +
      ((pairs A B + (pairs B B + pairs C B)) +
      (pairs A C + (pairs B C + pairs C C))) := by
    simp only [pairs, Fintype.sum_sum_type, Finset.sum_add_distrib]
    rfl
  rw [expand,pairs_symm A B,pairs_symm B C,pairs_symm C A]
  dsimp only [A,B,C,count]
  rw [double,double,double,mixed,mixed,mixed]
  dsimp only [a,b,c]
  ring

theorem pairs_place (l m n : ℕ) :
    pairs (segment (place l m n)) (segment (place l m n)) = 2 * H l m n := by
  rw [ordered_count,count_place]

#print axioms pairs_place
end
end Harborth.Upper
