import TripOneSwap

namespace Harborth.TripArc.One
open Harborth.Two Harborth.MainConjecture
open Harborth.Two.GridModel (F lab)
open scoped Classical
noncomputable section
variable {m n : ℕ} (P : Stars 1 (m+1) (n+1))

def bit (e d : Cell m n) := decide (turn (score P) e d = 1)

theorem bit_symm (e d : Cell m n) : bit P e d = bit P d e := by
  unfold bit turn
  rw [score_symm]

theorem bit_free (e d : Cell m n) (h : bit P e d = true) : Bip.Free e d := by
  have he : score P (e.1,d.2) (d.1,e.2) = 1 := of_decide_eq_true h
  unfold score at he
  split at he
  · rename_i k
    exact ⟨k.1,k.2.1.symm⟩
  · contradiction

theorem bit_count :
    (∑ e, ∑ d, (if bit P e d then 1 else 0 : ℕ)) / 2 = P.cr := by
  rw [← score_sum,← turn_sum (score P)]
  congr 1
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => ?_
  have h : turn (score P) e d = 0 ∨ turn (score P) e d = 1 := by
    unfold turn score
    split <;> omega
  rcases h with h|h <;> simp [bit,h]

def model (σ : Row m → Equiv.Perm (Row n)) (e d : Cell m n) : F :=
  if e.1 = d.1 then
    if (σ e.1).symm e.2 < (σ e.1).symm d.2 then 1 else 0
  else if bit P e d then 1 else 0

theorem data {c : ℕ} (D : Crossings m n c)
    (hh : ∀ e d, Support.hits F D e d = if bit P e d then 1 else 0) :
    Nonempty (Data (lab m n) D) := by
  choose σ ord using row_order P
  have cross (e d) (h : Bip.Free e d) : model P σ e d = Support.hits F D e d := by
    rw [model,if_neg h.1,hh]
  have row (i j k) (_ : j ≠ k) : model P σ (i,j) (i,k) =
      if (σ i).symm j < (σ i).symm k then 1 else 0 := by simp [model]
  refine ⟨σ,?_⟩
  intro A bal clean
  rw [← Bip.decompose D σ A (model P σ) cross row clean.col]
  refine Eq.trans ?_ (contract P bal)
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => ?_
  by_cases x : e = (0,0)
  · subst e; simp [clean.left]
  by_cases y : d = (0,0)
  · subst d; simp [clean.right]
  obtain ⟨i,j⟩ := e
  obtain ⟨k,l⟩ := d
  by_cases a : j = l
  · subst l; simp [clean.col]
  by_cases b : i = k
  · subst k
    by_cases hi : i = 0
    · subst i; simp [clean.special]
    rw [row i j l a,ord i hi j l a]
  rw [cross _ _ ⟨b,a⟩,hh,regular P ⟨b,a⟩ x y]
  simp [bit]

theorem stars_lower (hm : 0 < m) (hn : 0 < n) : H 1 (m+1) (n+1) ≤ P.cr := by
  obtain ⟨c,D,hh,hc⟩ := Bip.enumerate F (bit P) (bit_symm P) (bit_free P)
  obtain ⟨R⟩ := data P D hh
  rw [← bit_count, hc, Nat.mul_div_cancel_left c (by decide)]
  exact lower R hm hn

#print axioms stars_lower
end
end Harborth.TripArc.One
