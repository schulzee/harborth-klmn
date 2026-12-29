import SpokeStrictTrace
import SpokeMomentHigh
import SpokeZeroLow

/-! Proposition 5.1. The mixed equations annihilate all the moments
needed for diagonal descent, in both orientations. -/
namespace Harborth.BasePaper.Spoke
open Polynomial Finset Harborth.ParallelSmallOdd Pencil Coupled
noncomputable section
variable {a d h m n : ℕ} {K : Type} [Field K] [CharP K 2]
variable (G : Grid K (2*a+1) (2*d)) (z : Fin (2*h+1) → K)
    (D : TripArc.Stars (2*a+1) (2*d) (2*h+1))
    (F : PolyMat K a d h)

open Harborth.Paper1

def powerIdx (hd : 0 < d) (p : Index a d h) : Fin (a+d-1+2) :=
  ⟨p.j,by have := p.hj; omega⟩

omit [CharP K 2] in
theorem M_symm (sym : ∀ i j, F i j = F j i) (m : ℕ) (p q : Index a d h) :
    M F m p q = M F m q p := by rw [M,M,sym,add_comm (p.k-h)]

omit [CharP K 2] in
theorem forward_eval (hd : 0 < d) (i : Fin (2*h+1)) (p q : Index a d h)
    (α β : Fin (a+d-1+1)) :
    pair (G.S i) (G.U d) D (a+d-1) (monoBiv (powerIdx hd p) (powerIdx hd q)) α β =
      traceForm G D false i α β p q := by
  rw [Grid.pair_mono]
  simp only [traceForm,turn,Bool.false_eq_true,if_false,Grid.S,Grid.U,Grid.spoke,Grid.grid,
    powerIdx,mul_sum]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  ring

omit [CharP K 2] in
theorem reverse_eval (hd : 0 < d) (i : Fin (2*h+1)) (p q : Index a d h)
    (α β : Fin (a+d-1+1)) :
    pair (G.U d) (G.S i) D (a+d-1) (monoBiv (powerIdx hd q) (powerIdx hd p)) β α =
      traceForm G D true i α β p q := by
  rw [Grid.pair_mono]
  simp only [traceForm,turn,if_true,Grid.S,Grid.U,Grid.spoke,Grid.grid,powerIdx,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  ring

theorem strict_order (hd : 0 < d) (ht : ∀ j, G.t j ≠ 0) (hz : Function.Injective z)
    (ord : Orders F m n) (sym : ∀ i j, F i j = F j i) (van : Vanish G z D F) : n < m := by
  by_contra! small
  obtain ⟨p,q,ne⟩ := ord.spoke_ne
  apply ne
  suffices eq : M F m = 0 from congrFun (congrFun eq p) q
  apply G.spoke_matrix_total D hd rfl (b:=a+d-1) (by omega) hz (powerIdx hd) Index.k
    (fun i j e k => Index.ext (congrArg Fin.val e) k) (M F m) (M_symm F sym m)
    (fun _ _ e => ord.spoke_cap small e)
  · intro i l u v meet
    have t := spoke_lead G z D F van ord i l u v (matrix_meets D i l u v meet)
    simp only [ParallelSmallOdd.radial,map_sum,map_smul]
    simp only [ev_apply,evalBiv_monoBiv,powerIdx,smul_eq_mul]
    refine Eq.trans ?_ t
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    ring
  · intro e he _ r hr
    funext α β
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,ite_apply,Pi.zero_apply,forward_eval]
    exact trace_moment G z D F ht ord small hd hz van false α β e r
      (by omega) (by omega) he hr
  intro e he _ r hr
  funext β α
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,ite_apply,Pi.zero_apply,reverse_eval]
  exact trace_moment G z D F ht ord small hd hz van true α β e r
    (by omega) (by omega) he hr
#print axioms strict_order
end
end Harborth.BasePaper.Spoke
