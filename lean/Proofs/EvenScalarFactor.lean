import EvenScalarLine
namespace Harborth.EvenScalar.Grid
open Harborth.Paper1 Harborth.Paper2
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d i : ℕ} {J : Coeff K}
variable {G : Grid K (2*a) (2*d)}

theorem RowAlt.factor (t : G.RowAlt J) (s : StageCaps a d i J) (r : Fin (2*a)) (p : ℕ) (v : K) :
    part a d J (p+2) (G.s r) v (G.s r) =
      rowQ d (G.nextRows J) r p v + v^2 * rowQ d (G.nextRows J) r (p+2) v := by
  rw [line_first s _ _ (p+1) (t.sym r),t.line_second s r v p,t.line_second s r v (p+1),
    mul_add,add_assoc,← add_assoc (v * rowQ d (G.nextRows J) r (p+1) v),
    CharTwo.add_self_eq_zero,zero_add,← mul_assoc v v,sq]

theorem RowAlt.value (t : G.RowAlt J) (s : StageCaps a d i J) (hd : 3 ≤ d)
    (r : Fin (2*a)) (u v : K) :
    EvenStage.Tri.value (G.rowQuot J r) u v =
      (u+v) * ∑ p : Fin d, u^p.val * rowQ d (G.nextRows J) r p v := by
  let R := onQ a d J (G.s r)
  let W := G.nextRows J r
  let H := fun p => rowQ d (G.nextRows J) r p v
  have Rcap (p q : ℕ) (hq : d+1 ≤ q) : R p q = 0 := by
    unfold R
    rw [t.sym r]
    by_contra z; have := onQ_cap s z; omega
  have wcap (p q : ℕ) (hq : d ≤ q) : W p q = 0 := by
    by_contra z; have := (t.support s).cap _ _ _ z; omega
  have cap (p : ℕ) (hp : d ≤ p) : H p = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    have z : W p j = 0 := by by_contra z; have := (t.support s).cap _ _ _ z; omega
    rw [show G.nextRows J r p j = 0 from z,zero_mul]
  let U := fun p => line (d+2) (R p) v
  have source : EvenStage.Tri.value (G.rowQuot J r) u v = line (2*d) U u := by
    apply Finset.sum_congr rfl
    intro p _
    dsimp only [U]
    rw [← line_cut (n := 2*d) (by omega) (R p) v (fun j hj => Rcap p j (by omega))]
    unfold line
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by change R p j * _ * _ = _; ring
  have start : U 0 = v * H 0 := by
    have heq : H 0 = line (d+2) (W 0) v := (line_cut (m := d) (by omega) _ _ (wcap 0)).symm
    rw [heq]
    apply line_step (by omega)
    · exact wcap 0 _ (by omega)
    · exact t.diag r 0
    intro j
    change onQ a d J (G.s r) 0 (j+1) = G.nextRows J r 0 j
    rw [t.sym r,(t.support s).symm r]
    simp [nextRows,quotient]
  have rec' : line (2*d) U u = line (2*d) (fun p => v * H p) u + u * line (2*d) H u := by
    apply line_rec (by omega) _ _ _ _ (cap _ (by omega)) start.symm
    intro j
    rw [show U (j+1) = H j + v * H (j+1) from t.line_second s r v j,
      add_right_comm,CharTwo.add_self_eq_zero,zero_add]
  have eq : line (2*d) (fun p => v * H p) u = v * line (2*d) H u := by
    simp only [line,Finset.mul_sum,mul_assoc]
  rw [source,rec',eq,← add_mul,add_comm v u,line_cut (m := d) (by omega) _ _ cap]
  congr 1
  exact Finset.sum_congr rfl fun p _ => mul_comm _ _

#print axioms RowAlt.factor
#print axioms RowAlt.value
end
end Harborth.EvenScalar.Grid
