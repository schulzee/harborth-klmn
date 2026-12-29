import SevenTraceSquare
import SevenTraceDeriv
namespace Harborth.EvenStage.Data
open Harborth.Paper1 Harborth.Paper2
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d L m n : ℕ}

omit [CharP K 2] in
lemma JointIndependent.axes {D : Data K m n} (ind : D.JointIndependent)
    (k l p q : ℕ) : Nonempty (Axis D.x D.u k l × Axis D.u D.x p q) := by
  obtain ⟨A,ax,au⟩ := ind (fun i => lagWt D.x i * D.x i ^ (2*k)) 0
  obtain ⟨B,bx,bu⟩ := ind (fun i => lagWt D.x i * D.x i ^ (2*l+1)) 0
  obtain ⟨C,cx,cu⟩ := ind 0 (fun i => lagWt D.u i * D.u i ^ (2*p))
  obtain ⟨E,ex,eu⟩ := ind 0 (fun i => lagWt D.u i * D.u i ^ (2*q+1))
  exact ⟨⟨A,B,ax,bx,au,bu⟩,⟨C,E,cu,eu,cx,ex⟩⟩

lemma row_trace_of_square (D : Data K (2*a+1) (2*d)) (ind : D.JointIndependent)
    (adj : Adjacency D.matrix) {J : Func K}
    (e : rawS D.x D.u (D.traceRows J) = initialSquare D.x D.u (D.traceEdges J)) :
    D.RowTrace adj J := by
  intro Q eq p q k l hp hq hk hl
  have liftEq : D.traceRows J = liftedRow (D.tournaments adj) D.u Q := by
    funext b i j
    unfold traceRows liftedRow
    rw [eq]
    by_cases h : i = j
    · simp [h]
    simp only [tournaments,if_neg h,matrix,mul_assoc]
    split <;> simp
  obtain ⟨A,B⟩ := ind.axes k l p q
  rw [← rawZ_eq,← liftEq,odd_derivatives A B D.hx D.hu (by omega) (by omega)
    (by omega) (by omega) _ _ e]
  simp only [rawF,powerWeight,traceEdges,quad,LinearMap.coe_mk,AddHom.coe_mk,
    lagWt_eq_lagrangeWeight,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

set_option maxHeartbeats 900000 in
theorem odd_trace (D : Data K (2*a+1) (2*d)) (r : Fin (2*a+1)) (t : Fin (2*d))
    (ind : D.JointIndependent) (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    {J : Coeff K a d L} (hJ : J ∈ (D.along (root r t)).space a d L 1) :
    (D.along (root r t)).RowTrace adj (eval J) :=
  row_trace_of_square (a:=a) (d:=d) (D.along (root r t)) ind adj (J:=eval J) (D.odd_first_square r t ho adj hJ)


/- Reconstruct the row equation at a subsequent division. No tier system
on the quotient is assumed. Only its single half equation is needed. -/
set_option maxHeartbeats 900000 in
theorem odd_trace_quad (D : Data K (2*a+1) (2*d)) (r : Fin (2*a+1)) (t : Fin (2*d))
    (ho : orthogonal D.matrix) (adj : Adjacency D.matrix) (ind : D.JointIndependent)
    {J : Coeff K a d L} (cross : D.Cross J)
    (half : (D.along (root r t)).halfTest J = 0) :
    (D.along (root r t)).RowTrace adj (eval J) := by
  have e := D.odd_half_exchange ho adj (path_root r t) J
  let A := D.along (root r t)
  change D.quad D.matrix (halfProd J) -
    (A.quad A.lift (halfProd J) + A.quad A.lift (flip (halfProd J))) = 0 at e
  rw [← map_add,half_prod_sum,map_add,A.half_quad,half,
    zero_add,← A.square_quad J (D.root_binary r t)] at e
  have h : rawS D.x D.u (D.common J) = initialSquare D.x D.u (A.edges J) :=
    (D.row_square adj cross).symm.trans (sub_eq_zero.mp e)
  exact row_trace_of_square (a:=a) (d:=d) A ind adj (J:=eval J) h

theorem odd_trace_half (D : Data K (2*a+1) (2*d)) (r : Fin (2*a+1)) (t : Fin (2*d))
    (ho : orthogonal D.matrix) (adj : Adjacency D.matrix) (ind : D.JointIndependent)
    {J : Coeff K a d L} (cross : D.Cross J)
    (half : ∀ z, J z ≠ 0 → (D.along (root r t)).key J
      z.val.1.1 z.val.2.1 z.val.1.2 z.val.2.2 = 0) :
    (D.along (root r t)).RowTrace adj (eval J) := by
  apply D.odd_trace_quad r t ho adj ind cross
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases h : J z = 0
  · rw [h,zero_mul]
  rw [half z h,mul_zero]

#print axioms odd_trace
#print axioms odd_trace_half
end
end Harborth.EvenStage.Data
