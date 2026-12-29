import TripCutBlocks

namespace Harborth.TripArc.Cut
open Harborth.Upper Harborth.MainConjecture
open scoped Classical
noncomputable section
variable {l m n a b c d : ℕ} (D : Drawing l m n)

def score (e f : Edge l m n) : ℕ := if hits D e f then 1 else 0

theorem score_symm (e f) : score D e f = score D f e := by
  have s : ∀ x y : Edge l m n, Separate x y → Separate y x :=
    fun _ _ h => ⟨h.1.symm,h.2.2.1.symm,h.2.1.symm,h.2.2.2.symm⟩
  have h : hits D e f ↔ hits D f e := and_congr ⟨s e f,s f e⟩ (not_congr disjoint_comm)
  by_cases u : hits D e f
  · rw [score,score,if_pos u,if_pos (h.mp u)]
  rw [score,score,if_neg u,if_neg (mt h.mpr u)]

lemma twice_sum {X : Type} [Fintype X] (u : X → Edge l m n) :
    2 * ((∑ e, ∑ f, score D (u e) (u f)) / 2) = ∑ e, ∑ f, score D (u e) (u f) := by
  let ord := Fintype.equivFin X
  let g (e f : X) := if ord e < ord f then score D (u e) (u f) else 0
  have split (e f : X) : score D (u e) (u f) = g e f + g f e := by
    rcases lt_trichotomy (ord e) (ord f) with i | i | i
    · simp [g,i,i.not_gt]
    · obtain rfl := ord.injective i
      simp [g,score,hits,Separate]
    · simp [g,i,i.not_gt,score_symm D (u e) (u f)]
  have h : (∑ e, ∑ f, score D (u e) (u f)) = 2 * ∑ e, ∑ f, g e f := by
    simp_rw [split,Finset.sum_add_distrib]
    rw [two_mul,Finset.sum_comm (f := fun e f => g f e)]
  rw [h,Nat.mul_div_cancel_left _ (by decide)]

def block (C : Cut l m n a b) (R : Cut l m n c d) :=
  ∑ e, ∑ f, score D (C.edge e) (R.edge f)

theorem double (C : Cut l m n a b) : 2 * Bip.count (C.draw D) = block D C C := by
  rw [C.count_eq]
  exact twice_sum D C.edge

theorem all_double : 2 * count D = ∑ e, ∑ f, score D e f :=
  twice_sum D id

theorem expand (C : Cut l m n a b) (R : Cut l m n c d)
    {i j : ℕ} (W : Cut l m n i j)
    (split : ∀ g : Edge l m n → ℕ,
      (∑ e, g (W.edge e)) = (∑ e, g (C.edge e)) + ∑ e, g (R.edge e)) :
    2 * Bip.count (W.draw D) = block D C C + block D C R + (block D R C + block D R R) := by
  rw [double]
  unfold block
  rw [split (fun e => ∑ f, score D e (W.edge f))]
  simp_rw [split (score D _),Finset.sum_add_distrib]

def pureCount := Bip.count (ab.draw D) + Bip.count (bc.draw D) + Bip.count (ca.draw D)
def cutCount := Bip.count (cutA.draw D) + Bip.count (cutB.draw D) + Bip.count (cutC.draw D)

theorem decompose :
    2 * count D =
      block D ab ab + block D ab bc + block D ab ca +
      block D bc ab + block D bc bc + block D bc ca +
      block D ca ab + block D ca bc + block D ca ca := by
  rw [all_double, sumAll (fun e => ∑ d, score D e d)]
  simp_rw [sumAll (score D _),Finset.sum_add_distrib]
  unfold block
  ring

theorem pure_le : pureCount D ≤ count D := by
  have h := decompose D
  have i := double D ab
  have j := double D bc
  have k := double D ca
  unfold pureCount
  omega

/-- Every crossing involving two edge colours belongs to one cut.
A crossing internal to one block belongs to two cuts. -/
theorem identity : count D + pureCount D = cutCount D := by
  have h := decompose D
  have i := double D ab
  have j := double D bc
  have k := double D ca
  have x := expand D ab ca cutA sumA
  have y := expand D bc ab cutB sumB
  have z := expand D ca bc cutC sumC
  unfold pureCount cutCount
  omega

#print axioms identity
#print axioms pure_le
end
end Harborth.TripArc.Cut
