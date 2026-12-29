import ThreeOdd47Prepare
import ThreeOdd47MixedSamples
namespace Harborth.ThreeOdd47.Slot
open Finset Harborth.BasePaper.Pencil Harborth.Upper
open Harborth.ThreeOdd47.Mixed (entry tri_cycle pair_cycle tri)
noncomputable section
variable {a b : ℕ} (G : B1 a b 1)
def z (p : Grid a b) : Fin 2 → T a b := ![.inl p.1,.inr p.2]
def atom (i j : Fin 2) : Kernel a b := fun p q =>
  entry G (starC 0 (z p i)) (starC 0 (z q j))
def deltaX : Kernel a b := fun p q => if p.1 = q.1 then 1 else 0
def deltaY : Kernel a b := fun p q => if p.2 = q.2 then 1 else 0

theorem spoke_rev (p : Grid a b) (r : T a b) :
    entry G (starC 0 r) (.inl p) =
      entry G (.inl p) (starC 0 r) + if r = .inl p.1 ∨ r = .inr p.2 then 1 else 0 := by
  have eq : Separate (.inl p) (starC (0 : Fin 1) r) ↔ ¬ (r = .inl p.1 ∨ r = .inr p.2) := by
    rw [Mixed.sep,not_or]
  unfold entry
  split
  next h =>
    have g := G.adj (.inl p) (starC 0 r) (by cases r <;> simp [starC]) (mt eq.mp (not_not.mpr h))
    rw [← CharTwo.add_eq_zero,← map_one (algebraMap Even47.F (K a b)),add_comm _ (_+_),
      add_right_comm,← map_add,g,CharTwo.add_self_eq_zero]
  next h => rw [G.disjoint _ _ (eq.mpr h),add_zero]

theorem expand : rect G = spoke G + (fun p q => spoke G q p) + deltaX + deltaY +
    atom G 0 0 + atom G 0 1 + atom G 1 0 + atom G 1 1 := by
  funext p q
  have u := pair_cycle G (tri_cycle 0 p.1 p.2) (tri_cycle 0 q.1 q.2)
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,tri,Matrix.cons_val_zero,
    Matrix.cons_val_succ,add_zero,spoke_rev] at u
  rw [← CharTwo.add_eq_zero]
  simp only [rect,Pi.add_apply,spoke,deltaX,deltaY,atom,z,Matrix.cons_val_zero,
    Matrix.cons_val_one]
  simp only [Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,false_or,or_false] at u
  exact Eq.trans (by ac_rfl) u

#print axioms expand
end
end Harborth.ThreeOdd47.Slot
