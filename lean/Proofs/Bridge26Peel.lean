import Bridge26

/-! K26n/K24n paper §3, weighted peeling from the finite parity data.
All sums over vertex pairs use ordered pairs and divide by two. -/
namespace Harborth.Bridge26
open Finset
noncomputable section

variable {α : Type} [Fintype α] [DecidableEq α] {a b c : ℕ}

/-- Crossing counts of the two stars against a fixed opposite vertex,
and local triangle orientations in the five-edge test. -/
structure Arc (α : Type) where
  side : α → Bool
  atU : Bits α
  atV : Bits α
  fromU : Bits α
  fromV : Bits α
  x : α → α → ℕ
  y : α → α → ℕ
  opposite : ∀ i j, i ≠ j → atV i j = !(atU i j)
  arc : ∀ i j, i ≠ j → side i = side j → fromU i j = fromV i j
  left : ∀ i j, i ≠ j → x i j % 2 = (1 + (atU i j).toNat + (fromU i j).toNat) % 2
  right : ∀ i j, i ≠ j → y i j % 2 = (1 + (atV i j).toNat + (fromV i j).toNat) % 2

def Arc.total (A : Arc α) := (∑ i, ∑ j, ((A.x i j : ℝ) + A.y i j)) / 2

omit [Fintype α] [DecidableEq α] in
theorem Arc.same (A : Arc α) (i j : α) (hne : i ≠ j) (h : A.side i = A.side j) :
    1 ≤ A.x i j + A.y i j := by
  have hu := A.left i j hne
  have hv := A.right i j hne
  rw [A.opposite i j hne, ← A.arc i j hne h] at hv
  cases u : A.atU i j <;> cases f : A.fromU i j <;>
    simp [u,f] at hu hv <;> omega

theorem Arc.bound (A : Arc (Fin (2*b))) : (b:ℝ) * (b - 1 : ℝ) ≤ A.total := by
  let w : Fin (2*b) → ℝ := fun _ => 1
  let p : Bits (Fin (2*b)) := fun _ _ => false
  have costBound : cost w (bit p p A.side) ≤ ∑ i, ∑ j, ((A.x i j : ℝ) + A.y i j) := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    split_ifs with h
    · obtain ⟨ne,he⟩ := h
      have eq : A.side i = A.side j := by
        cases hi : A.side i <;> cases hj : A.side j <;> simp_all [bit,cut,p]
      simpa [w] using (show (1:ℝ) ≤ A.x i j + (A.y i j : ℝ) by exact_mod_cast A.same i j ne eq)
    · positivity
  have eq := cost_diagonal w p A.side
  have sum : ∑ i, w i = 2 * (b:ℝ) := by simp [w]
  have sq : ∑ i, w i ^ 2 = 2 * (b:ℝ) := by simp [w]
  rw [sum, sq] at eq
  unfold total
  nlinarith [sq_nonneg (imb w A.side)]

theorem arcSum (A : Fin (2*a) → Arc (Fin (2*b))) :
    2 * (a:ℝ) * b * (b - 1 : ℝ) ≤ ∑ i, (A i).total := by
  have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (A i).bound)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul,
    Nat.cast_ofNat] at h
  simpa only [mul_assoc] using h

omit [Fintype α] [DecidableEq α] in
theorem clean_reverse (p r : Bits α) (s : α → Bool)
    (clean : ∀ i j, i ≠ j → bit p r s i j = false) : Reversed p r := by
  refine ⟨s,?_⟩
  intro i j h
  have e := clean i j h
  unfold bit at e
  cases a₁ : p i j <;> cases a₂ : r i j <;> cases f : cut s i j <;> simp_all

/-- Crossing data lost on deleting a pair of C vertices. The remaining
    vertices of C are indexed by Fin (2*c). -/
structure Peel (a b c : ℕ) where
  p : Bits (V a b)
  r : Bits (V a b)
  between : V a b → Bool
  clean : ∀ i j, i ≠ j → bit p r between i j = false
  rot : Fin (2*c) → Bits (V a b)
  cutsU : Fin (2*c) → V a b → Bool
  cutsV : Fin (2*c) → V a b → Bool
  ba : Fin (2*a) → Arc (Fin (2*b))
  ab : Fin (2*b) → Arc (Fin (2*a))

def Peel.pairs (P : Peel a b c) (t : ℝ) (i : Fin (2*c)) :=
  val t P.p (P.rot i) (P.cutsU i) + val t P.r (P.rot i) (P.cutsV i)

theorem Peel.pairs_ge (P : Peel a b c) (t : ℝ) (ht : 0 < t) :
    2 * (c:ℝ) * target a b t ≤ ∑ i, P.pairs t i := by
  have each (i : Fin (2*c)) : target a b t ≤ P.pairs t i := by
    rw [← diag t ht P.p]
    exact le_trans (reverse_triangle t ht P.p P.r _ (clean_reverse _ _ _ P.clean))
      (add_le_add (dist_le _ _ _ (P.cutsU i)) (dist_le _ _ _ (P.cutsV i)))
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => each i)

def Peel.drop (P : Peel a b c) (t : ℝ) :=
  (∑ i, P.pairs t i) + (∑ i, (P.ba i).total) + (∑ i, (P.ab i).total) / t

/-- Weighted baseline subtracted in Q. The arguments are half-sizes. -/
def baseline (a b c : ℕ) (t : ℝ) :=
  (a:ℝ) * (a - 1 : ℝ) * b * (b - 1 : ℝ) / t +
    (c:ℝ) * (c - 1 : ℝ) * target a b t +
    c * (2 * (a:ℝ) * b * (b - 1 : ℝ) + 2 * b * a * (a - 1 : ℝ) / t)

theorem peel (P : Peel a b c) (t : ℝ) (ht : 0 < t) (retained : ℝ) :
    retained - baseline a b c t ≤ retained + P.drop t - baseline a b (c+1) t := by
  have eq : baseline a b (c+1) t = baseline a b c t + 2 * c * target a b t +
      2 * (a:ℝ) * b * (b - 1 : ℝ) + 2 * b * a * (a - 1 : ℝ) / t := by
    unfold baseline
    push_cast
    ring
  rw [eq]
  unfold Peel.drop
  linarith only [P.pairs_ge t ht, arcSum P.ba, div_le_div_of_nonneg_right (arcSum P.ab) ht.le]

#print axioms peel
end
end Harborth.Bridge26
