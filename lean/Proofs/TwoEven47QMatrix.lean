import TwoEven47QMoment
namespace Harborth.TwoEven47.TraceSystem
open Even47 Finset Module Polynomial Matrix Harborth.EvenStage.Positive.Filtration
open Harborth.Paper1 Harborth.Paper2
noncomputable section
variable {k n t : ℕ} {Z : Type} [Field Z] [Algebra F Z] [CharP Z 2]
    (B : BipTable (k+2) (Fin n)) (l : A (k+2) → Z) (y : Fin n → Z) (b : Fin n)

def projectQ : Vec (k+2) n t Z →ₗ[Z] (Fin t × BoxIndex (k+2) → Z) where
  toFun f i := (f (.inl (i.2.1,i.1))).coeff i.2.2.val
  map_add' := by intros; funext i; simp
  map_smul' := by intros; funext i; simp

theorem injQ (hl : Function.Injective l) :
    Function.Injective ((projectQ (t:=t)).domRestrict (Qspace B l y b l t)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  apply Subtype.ext
  apply uniqueQ B l y b (by omega) hl v.property
  intro i
  let f : degreeLT Z (k+1) :=
    ⟨v.val (.inl i),mem_degreeLT.mpr (mem_box.mp (mem_space.mp v.property).1 _)⟩
  have h : f = 0 := by
    apply (degreeLTEquiv Z (k+1)).injective
    rw [map_zero]
    funext j
    exact congrFun hv (i.2,i.1,j)
  exact congrArg Subtype.val h

def test (v : Vec (k+2) n t Z) (i : Fin (n-t)) (h : BoxIndex (k+2)) :=
  ∑ r, weight l r * l r ^ h.1.val *
    (First B l y b v r (h.2.succ,i) + l r * First B l y b v r (h.2.castSucc,i))

theorem test_zero (hl : Function.Injective l) (v : Vec (k+2) n t Z)
    (hv : v ∈ Qspace B l y b l t) (i : Fin (n-t)) (h : BoxIndex (k+2)) :
    test B l y b v i h = 0 :=
  weightedQ B l y b hl v hv h.2.castSucc h.2.succ rfl i h.1

set_option maxHeartbeats 1200000 in
theorem test_mat (v : Vec (k+2) n t Z) (hv : v ∈ Qspace B l y b l t)
    (i : Fin (n-t)) (h : BoxIndex (k+2)) :
    test B l y b v i h = (mat y (fun c => (B.cells.block l b c)ᵀ) t (n-t)).mulVecLin
      (projectQ v) (i,h) := by
  have val (j : Left (k+2) t) (r : A (k+2)) :
      (v (.inl j)).eval (l r) =
        ∑ w : Fin (k+1), (v (.inl j)).coeff w.val * l r ^ w.val :=
    eval_eq_sum_degreeLTEquiv (mem_degreeLT.mpr (mem_box.mp (mem_space.mp hv).1 (.inl j))) (l r)
  simp only [test,First,coeff,val,mulVecLin_apply,mulVec,dotProduct,mat,of_apply,
    transpose_apply,BipTable.cells,Cells.block,phi,projectQ,LinearMap.coe_mk,AddHom.coe_mk,
    Fintype.sum_prod_type,sum_mul,mul_sum,← sum_add_distrib]
  conv_lhs =>
    enter [2,r]
    rw [sum_comm]
  conv_lhs => rw [sum_comm]
  apply sum_congr rfl
  intro m _
  conv_lhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  conv_rhs => rw [sum_comm]
  conv_rhs =>
    enter [2,c]
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro r _
  conv_lhs => rw [sum_comm]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro w _
  apply sum_congr rfl
  intro s _
  simp only [Fin.val_succ,Fin.val_castSucc,pow_add,weight_eq,lagWt_eq_lagrangeWeight]
  ring

#print axioms injQ
#print axioms test_mat
end
end Harborth.TwoEven47.TraceSystem
