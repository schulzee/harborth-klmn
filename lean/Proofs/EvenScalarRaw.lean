import EvenScalarPath
namespace Harborth.EvenScalar.Grid
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage
noncomputable section
variable {K : Type} [Field K] {a d i : ℕ} {J : EvenScalar.Coeff K}
variable (G : Grid K (2*a) (2*d))

theorem row_poly (s : StageCaps a d i J) (hd : 3 ≤ d)
    (r : Fin (2*a)) (u v : K) :
    poly a d J u (G.s r) v (G.s r) =
      EvenStage.Tri.value (fun p q : Fin (2*d) => onDiag a J (G.s r) p q) u v := by
  let c := onDiag a J (G.s r)
  have z (p q : ℕ) (t : d+2 ≤ p ∨ d+2 ≤ q) : c p q = 0 := by
    apply Finset.sum_eq_zero
    intro e _
    apply Finset.sum_eq_zero
    intro h _
    have w : J p e q h = 0 := by by_contra nz; have := s _ _ _ _ nz; omega
    rw [w,zero_mul]
  have eq : EvenStage.Tri.value (fun p q : Fin (2*d) => c p q) u v =
      line (2*d) (fun p => line (2*d) (c p) v) u := by
    simp only [EvenStage.Tri.value,line,Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  rw [eq,line_cut (m := d+2) (by omega) _ _ (by
    intro p hp; simp [line,fun q => z p q (.inl hp)])]
  apply Finset.sum_congr rfl
  intro p _
  dsimp only
  rw [line_cut (m := d+2) (n := 2*d) (by omega) (c p) v (fun q h => z p q (.inr h))]
  rw [mul_comm,line_part]

variable [CharP K 2]
theorem common_factor (s : StageCaps a d i J) (ex : Exchange J) (hd : 3 ≤ d)
    (r : Fin (2*a)) (u v : K) :
    poly a d J u (G.s r) v (G.s r) =
      (u+v)*EvenStage.Tri.value (G.rowQuot J r) u v := by
  let x := G.s r
  let R := onQ a d J x
  have sy (p q : ℕ) : R p q = R q p := by
    rcases le_total p q with l|l
    · exact onQ_le s ex x p q l
    exact (onQ_le s ex x q p l).symm
  have cap (p q : ℕ) (hp : d+1 ≤ p) : R p q = 0 := by
    by_contra nz; have := onQ_cap s nz; omega
  let U := fun p => line (d+2) (R p) v
  have raw : EvenStage.Tri.value (G.rowQuot J r) u v = line (d+2) U u := by
    rw [← line_cut (n := 2*d) (by omega) U u (by
      intro p hp; simp [U,line,fun q => cap p q (by omega)])]
    apply Finset.sum_congr rfl
    intro p _
    dsimp only [U]
    rw [← line_cut (n := 2*d) (by omega) (R p) v (fun q h => by rw [sy]; exact cap q p (by omega))]
    unfold line; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ => by change R p q * _ * _ = _; ring
  have start : part a d J 0 x v x = v * U 0 := by
    rw [← line_part]
    apply line_step (by omega)
    · rw [sy]; apply cap; omega
    · exact onDiag_zero ex _ _
    intro q
    rw [EvenScalar.Grid.flip ex,sy]
    have q0 (e h : ℕ) : Q d J q 0 e h = J (q+1) e 0 h := by
      unfold Q
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
      · simp
      intro j _ ne; simp [ne]
    simp only [R,onQ,onDiag,q0]
  have eq : poly a d J u x v x = line (d+2) (fun p => part a d J p x v x) u :=
    Finset.sum_congr rfl fun p _ => mul_comm _ _
  rw [raw,eq,line_rec (show 0 < d+2 by omega) _ (fun p => v * U p) U u (by
    simp [U,line,fun q => cap (d+1) q (by omega)]) start.symm (by
      intro j
      rw [line_first s x v j sy]
      change v * U (j+1) = U j + v * U (j+1) + U j
      rw [add_right_comm,CharTwo.add_self_eq_zero,zero_add])]
  simp only [line,add_mul,Finset.mul_sum,mul_assoc,Finset.sum_add_distrib]
  exact add_comm _ _

theorem raw_restriction (T : Fin (2*a) → Tournament (Fin (2*d)))
    (s : StageCaps a d i J) (ex : Exchange J) (hd : 3 ≤ d) :
    rawZ G.s G.u (OrderOne.restricted T G.s G.u (poly a d J)) = G.rowMoments T J := by
  have eq : OrderOne.restricted T G.s G.u (poly a d J) =
      liftedRow T G.u (fun r => EvenStage.Tri.value (G.rowQuot J r)) := by
    funext b p q
    unfold OrderOne.restricted liftedRow
    rw [G.common_factor s ex hd,CharTwo.sub_eq_add,mul_assoc]
  funext p q n
  rw [eq,rawZ_eq]
  rfl

#print axioms raw_restriction
end
end Harborth.EvenScalar.Grid
