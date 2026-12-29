import EvenScalarSelect
namespace Harborth.EvenScalar.Grid
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage
noncomputable section
variable {K : Type} [Field K] {a d : ℕ}
variable (G : Grid K (2*a) (2*d)) (φ : Mask K (2*a) (2*d))
variable (ψ : OrderOne.Vertical K a d)

private theorem commuteH {M N : Type} [Fintype M] [Fintype N] (f : M → M → N → N → K) :
    (∑ r, ∑ t, ∑ j, ∑ i, f r t j i) = ∑ t, ∑ r, ∑ i, ∑ j, f r t j i := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => Finset.sum_comm

private theorem commuteV {M N : Type} [Fintype M] [Fintype N] (f : M → N → N → M → K) :
    (∑ r, ∑ i, ∑ j, ∑ t, f r i j t) = ∑ t, ∑ r, ∑ i, ∑ j, f r i j t := by
  rw [Finset.sum_comm (f := fun t r => ∑ i, ∑ j, f r i j t)]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm (f := fun t i => ∑ j, f r i j t)]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

theorem tests_eq (J : EvenScalar.Coeff K) :
    G.functional φ ψ J = OrderOne.tests G.s G.u φ ψ (poly a d J) := by
  funext p q k l
  simp only [functional,mom,H,wt,onCols,onRows,Finset.mul_sum,Finset.sum_mul]
  rw [commuteH,commuteV]
  simp only [OrderOne.tests,rawF,powerWeight,OrderOne.lifted,lagWt_eq_lagrangeWeight,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

def grid (D : Data K (2*a) (2*d)) (ha : 3 ≤ a) (hd : 3 ≤ d) : Grid K (2*a) (2*d) :=
  ⟨D.x,D.u,D.hx,D.hu,by omega,by omega⟩

theorem key_step {J L : EvenScalar.Coeff K} {i : ℕ} (s : StageCaps a d (i+1) L)
    (div : Divide J L) (h : LexHalf L (fun f g e y =>
      G.functional φ ψ J (f+1) g e y + G.functional φ ψ J f (g+1) e y))
    (ex : Exchange L) (m : OrderTwo.Pair a d) (nz : entry L m ≠ 0) :
    OrderTwo.keyValue (G.functional φ ψ L) m = 0 ∨
      OrderTwo.keyValue (G.functional φ ψ L) m.swap = 0 := by
  have zero (t : OrderTwo.Pair a d) (u : entry L t ≠ 0) (lo : ltSlot t) :
      OrderTwo.keyValue (G.functional φ ψ L) t = 0 := by
    unfold OrderTwo.keyValue gap
    rw [G.functional_div φ ψ s div,G.functional_div φ ψ s div]
    exact h _ _ _ _ u (by simpa only [ltSlot,Fin.lt_def,Fin.ext_iff] using lo)
  by_cases lo : ltSlot m
  · exact .inl (zero m nz lo)
  have w : entry L m.swap = entry L m := ex.1 _ _ _ _
  right
  apply zero _ (by rwa [w])
  by_contra n
  have x : m.1.1 = m.2.1 := by unfold ltSlot at lo n; simp only [Prod.swap] at n; omega
  have y : m.1.2 = m.2.2 := by unfold ltSlot at lo n; simp only [Prod.swap] at n; omega
  exact nz (by unfold entry; rw [x,y,ex.2])

#print axioms tests_eq
#print axioms key_step
end
end Harborth.EvenScalar.Grid
