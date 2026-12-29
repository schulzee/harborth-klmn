import PencilMatrix
import TripStarsDefs
namespace Harborth.TripArc.Stars
open Harborth.BasePaper Harborth.Upper Harborth.Ribbon
open scoped Classical
noncomputable section
variable {l m n : ℕ} {K : Type} [Field K] [CharP K 2]



/-- The edge-pair matrix on a regular drawing in all three sizes. -/
def matrix (P : Stars l m n) (K : Type) [Field K] (e d : Edge l m n) :=
  interaction K (P.pathOf e) (P.pathOf d)

theorem sep {P : Stars l m n} {e d} (h : P.wt e d ≠ 0) : Upper.Separate e d := by
  by_contra ne
  simp [wt,ne] at h

theorem wt_symm (P : Stars l m n) (e d) : P.wt e d = P.wt d e := by
  by_cases h : Upper.Separate e d
  · have h' : Upper.Separate d e := ⟨h.1.symm,h.2.2.1.symm,h.2.1.symm,h.2.2.2.symm⟩
    simp [wt,h,h',number_symm (P.pathOf e) (P.pathOf d)]
  · have h' : ¬ Upper.Separate d e := fun a => h ⟨a.1.symm,a.2.2.1.symm,a.2.1.symm,a.2.2.2.symm⟩
    simp [wt,h,h']

theorem matrix_free (P : Stars l m n) {e d : Edge l m n} (h : Upper.Separate e d) :
    P.matrix K e d = (P.wt e d : K) := by
  refine Eq.trans (interaction_eq K (P.regular _ _ _ _ (edge_color e) (edge_color d) h.1 h.2.1 h.2.2.1 h.2.2.2)) ?_
  rw [wt,if_pos h]
  generalize number (P.pathOf e) (P.pathOf d) = i
  calc
    _ = ((i%2 + 2*(i/2) : ℕ) : K) := by rw [Nat.mod_add_div]
    _ = _ := by simp [show (2 : K) = 0 by simpa using CharP.cast_eq_zero K 2]

theorem matrix_cycle (P : Stars l m n) (Ψ : Edge l m n → Edge l m n → K)
    (rows : ∀ e, cycle PL.first PL.lastV (Ψ e)) (cols : ∀ d, cycle PL.first PL.lastV (fun e => Ψ e d)) :
    ∑ e, ∑ d, Ψ e d * P.matrix K e d = 0 :=
  contraction P.pos P.pathOf (fun e => P.path _ _ (edge_color e)) Ψ rows cols

theorem matrix_star (P : Stars l m n) {a b c : V l m n}
    (x : color a ≠ color b) (y : color a ≠ color c) (z : b ≠ c) :
    interaction K (P.pieces a b) (P.pieces a c) =
      if P.order a b < P.order a c then 1 else 0 := by
  rw [(P.spokes a b c x y z).value K]
  simp

omit [CharP K 2] in
lemma cycle_mul {z : Edge l m n → K} (h : cycle PL.first PL.lastV z) (a : K) :
    cycle PL.first PL.lastV (fun e => a * z e) := by
  intro v
  have eq := congrArg (fun t => a * t) (h v)
  simpa only [mul_add,Finset.mul_sum,mul_ite,mul_zero] using eq

theorem matrix_product (P : Stars l m n) {x y : Edge l m n → K}
    (hx : cycle PL.first PL.lastV x) (hy : cycle PL.first PL.lastV y) :
    ∑ e, ∑ d, x e * y d * P.matrix K e d = 0 := by
  apply P.matrix_cycle (fun e d => x e * y d)
  · exact fun e => cycle_mul hy (x e)
  · intro d
    simpa only [mul_comm (y d)] using cycle_mul hx (y d)

set_option maxHeartbeats 1200000 in
/-- The unpartitioned crossing identity of §3.2 now follows from the
single-coordinate cycle conditions on the actual polygonal drawing. -/
theorem matrix_tensor (P : Stars l m n) {I J : Type} [Fintype I] [Fintype J]
    (x : I → Edge l m n → K) (y : J → Edge l m n → K) (μ : Edge l m n → K)
    (cl : ∀ i j, cycle PL.first PL.lastV (fun e => μ e * x i e * y j e))
    (F : I × I → K) (Z : J × J → K) :
    ∑ e, ∑ d, μ e * μ d * tensorEval x F e d * tensorEval y Z d e * P.matrix K e d = 0 := by
  have h := ribbonTensor x y μ (fun p => P.matrix K p.1 p.2)
    (fun i j k t => by rw [Fintype.sum_prod_type]; exact P.matrix_product (x := fun e => μ e * x i e * y j e) (y := fun e => μ e * x k e * y t e) (cl i j) (cl k t)) F Z
  rw [Fintype.sum_prod_type] at h
  exact h

omit [CharP K 2] in
theorem matrix_rev_first (P : Stars l m n) {a b : V l m n} (h : color a ≠ color b)
    (s : List Segment) :
    interaction K (P.pieces b a) s = interaction K (P.pieces a b) s := by
  simp [P.rev a b h, interaction]

omit [CharP K 2] in
theorem matrix_rev_second (P : Stars l m n) {a b : V l m n} (h : color a ≠ color b)
    (s : List Segment) :
    interaction K s (P.pieces b a) = interaction K s (P.pieces a b) := by
  simp [P.rev a b h, interaction]

#print axioms matrix_tensor
#print axioms matrix_free
end
end Harborth.TripArc.Stars
