import EvenScalarDefect
namespace Harborth.EvenScalar.Grid
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage
noncomputable section
variable {K : Type} [Field K] [CharP K 2] [Infinite K] {a d i : ℕ}
variable {J L : EvenScalar.Coeff K}
variable (D : Data K (2*a) (2*d)) (r : Fin (2*a)) (t : Fin (2*d))
variable (ha : 3 ≤ a) (hd : 3 ≤ d)
variable (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
variable (ind : (grid D ha hd).Independent)
include ho
theorem successor_moment (s : StageCaps a d i J) (div : Divide J L) (ex : Exchange J)
    (cross : OrderOne.Crossed D (poly a d L))
    (st : StageA a d ((grid D ha hd).functional (OrderOne.Pmask D r t) (OrderOne.Vmask D r) J)
      ((grid D ha hd).rowMoments (D.tournaments adj) J))
    (p n : ℕ) (hp : p < d) (hn : n < 2*a) :
    EvenStage.Z (D.tournaments adj) D.x D.u
      (fun b => EvenStage.Tri.value (commonTable a d L (D.x b))) p p n = 0 := by
  let G := grid D ha hd
  have c := div.caps s
  obtain ⟨l,hl,eq⟩ : ∃ l < a, n = l+l ∨ n = l+1+l := ⟨n/2,by omega,by omega⟩
  have h (k : ℕ) (hk : k ≤ a) :
      EvenStage.Z (D.tournaments adj) D.x D.u
        (fun b => EvenStage.Tri.value (commonTable a d L (D.x b))) p p (k+l) =
        D.quad (lift D.matrix (root r t)) (probe a d L p k l) +
        D.quad (lift D.matrix (root r t)) (probe a d L p l k) := by
    have w := probe_defect D r t ho adj c hp hk hl
    simp only [Data.defect,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,
      sub_eq_zero,probe_flip a d (div.sym ex)] at w
    rw [← probe_rows D adj ha hd c cross p k l]
    exact w
  rcases eq with e|e
  · rw [e,h _ hl.le,CharTwo.add_self_eq_zero]
  have zero (b : Fin (2*a)) (u v : Fin (2*d)) : G.rowQuot J b u v = 0 :=
    quotient_zero s div (G.s b) u v
  have prev := st (p+1) hp p hp l hl.le l hl.le (by omega)
  have van : G.rowMoments (D.tournaments adj) J (p+1) p (l+l) = 0 := by
    simp [rowMoments,EvenStage.Z,response,EvenStage.Tri.value,zero]
  rw [van] at prev
  have shift (f g : ℕ) :
      OrderOne.Ftest D r t (poly a d L) f g (l+1) l +
      OrderOne.Ftest D r t (poly a d L) f g l (l+1) =
        G.functional (OrderOne.Pmask D r t) (OrderOne.Vmask D r) J f g l l := by
    have w := G.functional_div (OrderOne.Pmask D r t) (OrderOne.Vmask D r) c div f g l l
    rw [G.tests_eq _ _ L] at w
    exact w
  rw [e,h _ hl,probe_path,probe_path,add_add_add_comm,shift,shift]
  exact prev.symm

include ind
theorem successor_exchange (s : StageCaps a d i J) (div : Divide J L) (ex : Exchange J)
    (cross : OrderOne.Crossed D (poly a d L))
    (st : StageA a d ((grid D ha hd).functional (OrderOne.Pmask D r t) (OrderOne.Vmask D r) J)
      ((grid D ha hd).rowMoments (D.tournaments adj) J)) : Exchange L := by
  have cap := div.caps s
  have sym := div.sym ex
  apply exchange_of_common (G := grid D ha hd) ha hd cap sym
  intro b
  have col : EvenStage.Tri.Independent D.u := by
    intro j
    obtain ⟨A,_,h⟩ := ind (fun _ => 0) (fun i => if j = i then 1 else 0)
    exact ⟨A,h⟩
  have sy := commonTable_sym (a := a) (d := d) sym (D.x b)
  apply EvenStage.Tri.diagonal_coeff D.hu sy (D.tournaments adj b)
  apply Wide.alternating D.hu (by omega) col sy (commonTable_bound cap (D.x b))
    (D.tournaments adj b)
  intro p hp
  exact separate_rows (D.tournaments adj) D.x D.hx D.u
    (fun j => EvenStage.Tri.value (commonTable a d L (D.x j))) p p
    (fun k hk l hl => successor_moment D r t ha hd ho adj s div ex cross st p _ hp (by omega)) b

#print axioms successor_exchange
end
end Harborth.EvenScalar.Grid
