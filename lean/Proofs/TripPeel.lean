import TripPeelCore

/-! General reversed-pair peeling. An uncrossed pair is enough.
No topological contraction or assumption on the other stars is needed. -/
namespace Harborth.TripArc.Peel
open Harborth.MainConjecture Cut Finset
open scoped Classical
variable {l m n : ℕ}

theorem increment (l m n : ℕ) :
    H l m (n+2) = H l m n + (m*z l+l*z m) + n*z (l+m) := by
  have half (i : ℕ) : i*(n+2)/2 = i*n/2+i := by rw [mul_add]; omega
  unfold H
  rw [z_add n 2,show z 2 = 0 by rfl, Nat.mul_div_cancel _ (by decide : 0 < 2),
    half,half,z_add l m]
  ring

theorem remove_pair (D : Drawing l m (n+2)) (u v : Fin (n+2)) (hne : u ≠ v)
    (clean : cross D (star u) (star v) = 0) :
    ∃ c : Fin n ↪ Fin (n+2), (∀ i, u ≠ c i ∧ v ≠ c i) ∧
      count (D.pull (.refl _) (.refl _) c) + (H l m (n+2) - H l m n) ≤ count D := by
  obtain ⟨c,avoid,part⟩ := separate u v hne
  refine ⟨c,avoid,?_⟩
  have a := split_count D u v c part
  rw [loss_eq,loss_eq] at a
  have b := two_core D u v hne clean
  have each (i : Fin n) : z (l+m) ≤
      cross D (star u) (star (c i)) + cross D (star v) (star (c i)) :=
    third D cutC u v (c i) hne (avoid i).1 (avoid i).2 clean
  have t := sum_le_sum (s:=univ) (fun i _ => each i)
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at t
  rw [increment]
  omega

theorem reversed_pair (hn : 2 ≤ n) (D : Drawing l m n) (u v : Fin n) (hne : u ≠ v)
    (clean : cross D (star u) (star v) = 0) :
    cr l m (n-2) + (H l m n - H l m (n-2)) ≤ count D := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
  obtain ⟨c,_,ineq⟩ := remove_pair D u v hne clean
  rw [Nat.add_sub_cancel]
  exact le_trans (Nat.add_le_add_right (cr_le_count _) _) ineq

#print axioms remove_pair
#print axioms reversed_pair
end Harborth.TripArc.Peel
