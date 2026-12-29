import ThreeOdd47FirstAtom

/-! R96 Step 9 before exchanging the y-exponents. The zero case is (9.2)
before the exchange, with the monomial weight absorbed into A and B. -/
namespace Harborth.ThreeOdd47.Slot.First
open MvPolynomial
noncomputable section
variable {a b e g h i : ℕ} {G : B1 a b 1}
variable (V : Operator a b e g h i)

theorem Operator.right (A B : Poly a b) :
    V.act (M G (xi * (mono 0 1 0 0 * A^2 + mono 0 0 0 1 * B^2))) =
    (M G ((mono e i g h + mono g i e h) * A + (mono e h g i + mono g h e i) * B))^2 := by
  have l : xi * (mono 0 1 0 0 * A^2 + mono 0 0 0 1 * B^2) =
      (mono 1 1 0 0 * A^2 + mono 0 1 1 0 * A^2) +
      (mono 1 0 0 1 * B^2 + mono 0 0 1 1 * B^2) := by
    simp [xi,mono]; ring
  rw [l]
  simp only [M,add_mul,map_add,CharTwo.add_sq]
  exact congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (V.fold_atom (spoke_binary G) A false false)
      (V.fold_atom (spoke_binary G) A true false))
    (congrArg₂ (· + ·) (V.fold_atom (spoke_binary G) B false true)
      (V.fold_atom (spoke_binary G) B true true))

theorem Operator.left (A : Poly a b) :
    V.act (fold (col G) (mono 0 1 1 0 * A^2)) =
    (fold (col G) (A * mono g (h+i) e 0))^2 := by
  refine (V.fold_atom (col_binary G) A true false).trans ?_
  congr 1
  simp only [fold_apply,at_mul,at_mono]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  unfold col
  split
  · next hq => rw [hq.1,pow_add]; simp; ring_nf; simp
  · simp

theorem mkOp (a b : ℕ) (le : e ≤ a) (lg : g ≤ a) (lh : h ≤ b) (li : i ≤ b) :
    Nonempty (Operator a b e g h i) := by
  obtain ⟨L,U,d,u⟩ := ops a b e g i h
  exact ⟨⟨L,U,d,u,le,lg,lh,li⟩⟩

theorem derivative {A B : Poly a b}
    (hs : M G (xi * (mono 0 1 0 0 * A^2 + mono 0 0 0 1 * B^2)) = 0) :
    ∀ e ≤ a, ∀ g ≤ a, ∀ h ≤ b, ∀ i ≤ b,
      M G ((mono e i g h + mono g i e h) * A + (mono e h g i + mono g h e i) * B) = 0 := by
  intro e le g lg h lh i li
  obtain ⟨W⟩ := mkOp a b le lg lh li
  have u := W.right (G:=G) A B
  rw [hs,map_zero] at u
  exact sq_eq_zero_iff.mp u.symm

theorem derivative_eq {A B J : Poly a b}
    (hs : fold (col G) (mono 0 1 1 0 * J^2) =
      M G (xi * (mono 0 1 0 0 * A^2 + mono 0 0 0 1 * B^2))) :
    ∀ e ≤ a, ∀ g ≤ a, ∀ h ≤ b, ∀ i ≤ b,
      fold (col G) (J * mono g (h+i) e 0) =
      M G ((mono e i g h + mono g i e h) * A + (mono e h g i + mono g h e i) * B) := by
  intro e le g lg h lh i li
  obtain ⟨W⟩ := mkOp a b le lg lh li
  have u := congrArg W.act hs
  rw [W.left,W.right] at u
  rw [← CharTwo.add_eq_zero,← sq_eq_zero_iff,CharTwo.add_sq,u,CharTwo.add_self_eq_zero]

#print axioms derivative
#print axioms derivative_eq
end
end Harborth.ThreeOdd47.Slot.First
