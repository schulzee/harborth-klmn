import OddTwoStarOrder
import OddTwoStarGauge

/-! Card 142, §3. On either axis the two increasing triangles differ
from one strict total order by a source function. -/
namespace Harborth.SplitAll
open Harborth.EvenScalar Harborth.EvenScalar.Grid Harborth.EvenStage.OddTwo.Star
open Harborth.Paper1 Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {n N a b : ℕ}

def triangle (K : Type) [Field K] (C : Fin n → Bool) (i j : Fin n) : K :=
  if C i = C j ∧ i < j then 1 else 0

def rank (C : Fin n → Bool) (i : Fin n) : ℕ :=
  if C i then n - 1 - i.val else n + i.val

def order (K : Type) [Field K] (C : Fin n → Bool) (i j : Fin n) : K :=
  if rank C i < rank C j then 1 else 0

omit [CharP K 2] in
lemma ordered (C : Fin n → Bool) : Ordered (order K C) := by
  apply ordered_of_sort (rank C) _ _ (by intros; rfl)
  intro i j h
  unfold rank at h
  split_ifs at h <;> omega

lemma triangle_order (C : Fin n → Bool) (i j : Fin n) (ne : i ≠ j) :
    triangle K C i j = order K C i j + (if C i then 1 else 0) + 0 := by
  unfold triangle order rank
  cases hi : C i <;> cases hj : C j <;>
    simp <;> (try split_ifs) <;> first | omega | simp [CharTwo.add_self_eq_zero]

lemma triangle_zero {x : Fin n → K} (hx : Function.Injective x)
    (size : a+b+3 = n) (C : Fin n → Bool) (P : K → K → K)
    (rep : Rep a b P) (u : ∀ y, Deg a (fun s => P s y)) (v : ∀ s, Deg b (P s))
    (tests : ∀ r l : ℕ, r ≤ b → l ≤ a → localTest x (triangle K C) P r l = 0) : P = 0 := by
  apply detect hx (ordered C) size rep
  intro r l hr hl
  rw [← clean_test hx (by omega) P u v (by omega : r+a+3 ≤ n) (by omega : l+b+3 ≤ n)
    (triangle K C) (order K C) (fun i => if C i then 1 else 0) (fun _ => 0)
    (triangle_order C)]
  exact tests r l hr hl

/-- Formula (7), with the outer variable first. -/
def entry (K : Type) [Field K] (B : Fin N → Bool) (C : Fin n → Bool)
    (c b : Fin N) (i j : Fin n) : K :=
  (if B c = B b then 1 else 0) * (if C i = C j then 1 else 0) *
    (1 + (if c > b then 1 else 0) + (if i > j then 1 else 0) +
      (if c = b ∧ B c then 1 else 0) + (if i = j ∧ C i then 1 else 0)) +
    (if c = b ∧ C i then 1 else 0) + (if i = j ∧ B c then 1 else 0)

omit [CharP K 2] in
lemma crossing (B : Fin N → Bool) (C : Fin n → Bool)
    {c b : Fin N} {i j : Fin n} (hb : B c = B b) (hi : C i = C j)
    (lt : c < b) (less : i < j) : entry K B C c b i j = 1 := by
  simp [entry,hb,hi,lt.ne,less.ne,lt.not_gt,less.not_gt]

lemma entry_clean (B : Fin N → Bool) (C : Fin n → Bool) (c b : Fin N) :
    ∃ σ θ : Fin n → K, ∀ i j, i ≠ j →
      entry K B C c b i j =
        (if B c = B b then triangle K C i j else 0) + σ i + θ j := by
  let δ : K := if B c = B b then 1 else 0
  let v : K := (if c > b then 1 else 0) + (if c = b ∧ B c then 1 else 0)
  refine ⟨fun i => δ * (if C i then 0 else v) + (if c = b ∧ C i then 1 else 0),
    fun j => δ * (if C j then v else 0), ?_⟩
  intro i j ne
  have e : (1 : K) + (if i > j then 1 else 0) = if i < j then 1 else 0 := by
    rcases lt_or_gt_of_ne ne with h|h <;> simp [h,h.not_gt,CharTwo.add_self_eq_zero]
  have f : (1 : K) + (if c > b then 1 else 0) + (if i > j then 1 else 0) +
      (if c = b ∧ B c then 1 else 0) = (if i < j then 1 else 0) + v := by
    rw [← e]; unfold v; ring
  simp only [entry,ne,false_and,↓reduceIte,add_zero,f,triangle,δ]
  cases hi : C i <;> cases hj : C j <;> by_cases eq : B c = B b <;>
    simp [eq,CharTwo.add_self_eq_zero,add_assoc,add_comm]

#print axioms triangle_zero
#print axioms entry_clean
end
end Harborth.SplitAll
