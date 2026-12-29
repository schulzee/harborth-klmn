import TenRowHalf
namespace Harborth.EvenStage.Ten
open Harborth.PoleCoefficients Finset
noncomputable section
variable {K : Type} [Field K] {D : Data K 9 10} {J : Arr K}
open Harborth.Paper1 Harborth.Paper2
variable [CharP K 2]
theorem Basic.row_trace (F : Basic D J) (ind : D.JointIndependent)
    (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    {P : Pairing K 9 10} (hp : Path P) (hl : D.lift = lift D.matrix P)
    (bin : ∀ p i q j, D.lift p i q j ^ 2 = D.lift p i q j) (hkey : Key D J) :
    Data.RowTrace (a:=4) (d:=5) D adj (eval J) := by
  obtain ⟨N,n,h,key⟩ := F.half hkey
  have prod := prod_span F.span_mem n
  let G : Func K := fun u s v y => y*(u+v)*eval J u s v y*N u s v y
  let S : Func K := fun u s v y => s*(u+v)*eval J u s v y^2
  have h₁ : D.defect P G = 0 := exchange_prod D ho adj hp prod
  simp only [Data.defect,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,
    ← hl,sub_eq_zero,← map_add] at h₁
  have e : G + EvenStage.flip G = S - PoleCoefficients.halfKey (eval J) N := by
    funext u s v y
    change G u s v y + G v y u s = _
    simp only [G,S,Pi.sub_apply,PoleCoefficients.halfKey,h u s v y,h v y u s]
    rw [CharTwo.sub_eq_add u]
    ring
  rw [e,map_sub,key,sub_zero] at h₁
  apply Data.row_trace_of_square (a:=4) (d:=5) D ind adj
  rw [← row_square D adj h prod F.cross]
  refine h₁.trans ?_
  simp only [S,Data.quad,LinearMap.coe_mk,AddHom.coe_mk,initialSquare,Data.traceEdges,
    factor,lagWt_eq_lagrangeWeight,mul_pow,bin]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem Fits.row_trace (F : Fits D J) (ind : D.JointIndependent)
    (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    {P : Pairing K 9 10} (hp : Path P) (hl : D.lift = lift D.matrix P)
    (bin : ∀ p i q j, D.lift p i q j ^ 2 = D.lift p i q j) :
    Data.RowTrace (a:=4) (d:=5) D adj (eval J) := by
  exact F.basic.row_trace ind ho adj hp hl bin F.key

#print axioms Fits.row_trace
end
end Harborth.EvenStage.Ten
