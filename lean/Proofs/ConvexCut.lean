import ConvexCutExpand

/-! Convex grids, all pole orders. Off-row vanishing leaves a single
moment per row. Varying the split of the row exponents gives every
Vandermonde equation without exceeding the mixed degree bounds. -/
namespace Harborth.BasePaper.Spoke.Convex
open Harborth.Paper1 Harborth.EvenStage Finset
noncomputable section
variable {K : Type} [Field K] {a d c n : ℕ}

variable (u : Fin (2*a+1) → K) (t : Fin (2*d) → K)
    (R : Pairing K (2*a+1) (2*d)) (J : Extract.Box K c n)

open Harborth.SixColumn

lemma contract_diag (off : OffRow u t R J) (p q r s : ℕ) :
    contract R (tab u t J p q r s) =
      ∑ i, lagrangeWeight u i ^ 2 *
        evenResponse t (fun x y => R i x i y) (fun x y =>
          Extract.val J (t x) (u i) (t y) (u i)) r s * u i ^ (p+q) := by
  simp only [contract,LinearMap.coe_mk,AddHom.coe_mk]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm,sum_eq_single_of_mem i (mem_univ _)]
  · simp only [evenResponse,SixColumn.response,MM,SixColumn.M,mul_sum,sum_mul,wt,tab,mon,pow_add]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  intro j _ ne
  refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
  unfold tab
  rw [mul_comm (R i x j y),mul_assoc,off i j ne.symm x y,mul_zero]

theorem diag_cut (hu : Function.Injective u) (ht : Function.Injective t)
    (adj : Adjacency R) (kill : ∀ A B, cyclic B → bil R A B = 0)
    (caps : Caps a d J) (off : OffRow u t R J)
    (i : Fin (2*a+1)) (r s : ℕ) (hrs : r+s+2 ≤ 2*d)
    (hr : r+3 ≤ a+d) (hs : s+3 ≤ a+d) :
    evenResponse t (fun x y => R i x i y) (fun x y =>
      Extract.val J (t x) (u i) (t y) (u i)) r s = 0 := by
  refine M_inj hu (b:=fun j => lagrangeWeight u j ^ 2)
    (fun j => pow_ne_zero _ (lagrangeWeight_ne_zero hu j))
    (v:=fun j => evenResponse t (fun x y => R j x j y)
      (fun x y => Extract.val J (t x) (u j) (t y) (u j)) r s) ?_ i
  intro l hl
  let p := min l (a+d-s)
  let q := l-p
  have split : l = p+q := by omega
  have z := contract_zero u t R J hu ht adj kill caps p q r s (by omega) hrs
    (by omega) (by omega)
  rw [contract_diag u t R J off,← split] at z
  exact z

#print axioms diag_cut
end
end Harborth.BasePaper.Spoke.Convex
