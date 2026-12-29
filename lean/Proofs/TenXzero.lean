import TenDiscFits
import EvenScalarMask
import NineWeight

/-! §12.1, final equality in (xzero). The auxiliary polynomial and the
weight make the discrepancy invisible wherever the gauge is not required. -/
namespace Harborth.EvenStage.Ten
open Harborth.BasePaper.Spoke Finset
noncomputable section
variable {K : Type} [Field K] {D : Data K 9 10} {J B : Arr K}
set_option maxHeartbeats 1800000

open Harborth.EvenScalar

lemma xzero_box (fit : Fits D J) (fin : Final J) (P : Fin 3 → Fin 3 → K)
    {A : Polynomial K} (ha : A.natDegree ≤ 5) :
    Box 7 8 7 (fun s v y => (s+y)*colStrip J 5 s v y*value P s v*A.eval y) := by
  have bp : Box 2 2 0 (fun s v _ => value P s v) := by
    unfold value
    apply Eight.gaugeBoxSum
    intro i
    apply Eight.gaugeBoxSum
    intro j
    simpa only [pow_zero,mul_one,mul_assoc] using
      (Box.konst (P i j)).mul (Box.powers i.val j.val 0)
        (g:=2) (h:=2) (i:=0) (by omega) (by omega) (by omega)
  have ba : Box 0 0 5 (fun _ _ y => A.eval y) :=
    ⟨fun _ _ => Deg.konst _,fun _ _ => Deg.konst _,fun _ _ => ⟨A,ha,fun _ => rfl⟩⟩
  have bd : Box 3 3 1 (colStrip J 5) := fit.strip_box fin (.inl rfl)
  have b := Box.w.mul bd (g:=4) (h:=3) (i:=2) (by decide) (by decide) (by decide)
  have m := b.mul bp (g:=6) (h:=5) (i:=2) (by decide) (by decide) (by decide)
  exact m.mul ba (by decide) (by decide) (by decide)

theorem xzero [CharP K 2] (D : Data K 9 10) (r : Row) (t : Col)
    (fit : Fits (D.along (root r t)) J) (fin : Final J)
    (P : Fin 3 → Fin 3 → K) (T : Finset Row) (ht : T.card ≤ 5)
    (d : Row → Row → K) (c b : Row → Col → K)
    (gauge : ∀ p q j, p ≠ q → q ∉ T → value P (D.x p) (D.u j) ≠ 0 →
      (if hmask D r t p j q then (1:K) else 0) = d p q + c p j + b q j) :
    HH D r t (fun s v y => (s+y)*colStrip J 5 s v y*value P s v*(Nine.weightPoly D.x T).eval y) = 0 := by
  let G : Grid K 9 10 := ⟨D.x,D.u,D.hx,D.hu,by decide,by decide⟩
  let M : Mask K 9 10 := fun p q j => if hmask D r t p j q then 1 else 0
  let L : Mask K 9 10 := fun p q j => M p q j - (d p q + c p j + b q j)
  have split : Grid.Split M L := ⟨d,c,b,fun p q j _ => by unfold L; abel⟩
  let W := fun s v y => (s+y)*colStrip J 5 s v y*value P s v*(Nine.weightPoly D.x T).eval y
  have diag (s v : K) : W s v s = 0 := by simp [W,CharTwo.add_self_eq_zero]
  trans G.H M W
  · unfold HH Grid.H
    rw [sum_comm]
    rfl
  rw [G.visible split (xzero_box fit fin P (Nine.weightPoly_degree D.x T ht)) diag]
  refine sum_eq_zero fun q _ => sum_eq_zero fun p _ => sum_eq_zero fun j _ => ?_
  by_cases same : p = q
  · subst p; simp [CharTwo.add_self_eq_zero]
  by_cases exc : q ∈ T
  · simp [G,Nine.weightPoly_zero D.x T q exc]
  by_cases zero : value P (D.x p) (D.u j) = 0
  · simp [G,zero]
  have eq : L p q j = 0 := sub_eq_zero.mpr (gauge p q j same exc zero)
  rw [eq,mul_zero,zero_mul]

#print axioms xzero
end
end Harborth.EvenStage.Ten

