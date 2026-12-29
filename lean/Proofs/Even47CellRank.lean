import Even47Cells
import CountSpaceVariance

namespace Harborth.Even47.Cells
open Harborth.EvenStage.Positive.Filtration Module Finset
noncomputable section
variable {C K : Type} [Field K] [Algebra F K] [CharP K 2] {k : ℕ}
variable (D : Cells k C) (w : A k → K)

theorem disjoint (hk : 2 ≤ k) (hw : AlgebraicIndependent F w) (b i : C) :
    Disjoint (D.U w b i) (D.V w b i) := by
  apply graph_disjoint
  rw [D.decomp w hk hw.injective]
  exact Matrix.mulVec_injective_of_det_ne_zero (D.det w hk hw i)

def hits (i j : C) := univ.filter fun z : A k × A k =>
  z.1 ≠ z.2 ∧ D.R i j z.1 z.2 = 1

omit [CharP K 2] [Algebra F K] in
def ev (z : A k × A k) (i : BoxIndex k) :=
  w z.1 ^ i.1.val * w z.2 ^ i.2.val

theorem image (i j : C) (v : BoxIndex k → K) :
    ∃ c : A k × A k → K, (D.block w i j).mulVecLin v =
      ∑ z ∈ D.hits i j, c z • ev w z.swap := by
  refine ⟨fun z => weight w z.1 * weight w z.2 * (w z.1 + w z.2) *
    ∑ l, ev w z l * v l, ?_⟩
  funext l
  simp only [block,phi,Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct, Matrix.of_apply,
    hits, sum_filter,sum_mul]
  conv_rhs => rw [Fintype.sum_prod_type]
  simp only [Finset.sum_apply,ite_apply, Pi.zero_apply, Pi.smul_apply,smul_eq_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  by_cases he : p = q
  · simp [he,CharTwo.add_self_eq_zero]
  have bits : ∀ z : F, z = 0 ∨ z = 1 := by decide
  rcases bits (D.R i j p q) with h|h
  · simp [h]
  simp only [h,ne_eq,he,not_false_eq_true,and_self,if_true,map_one]
  simp only [mul_sum,sum_mul]
  refine sum_congr rfl fun t _ => ?_
  simp only [ev,Prod.swap_prod_mk,pow_add]
  ring

theorem cost (hk : 2 ≤ k) (hw : AlgebraicIndependent F w) (b i j : C) :
    Fintype.card (BoxIndex k) ≤
      finrank K ↥(D.U w b j ⊓ D.V w b i) + (D.hits i j).card := by
  have e := graph_inter (D.X w b j) (D.Y w b i)
  rw [D.decomp w hk hw.injective] at e
  rw [← e]
  refine Nat.add_le_add_left ?_ _
  let f : (↥(D.hits i j) → K) →ₗ[K] (BoxIndex k → K) :=
    { toFun := fun c => ∑ t, c t • ev w t.val.swap
      map_add' := by intros; simp [add_smul,sum_add_distrib]
      map_smul' := by intros; simp [smul_sum,mul_smul] }
  have sub : LinearMap.range (D.block w i j).mulVecLin ≤ LinearMap.range f := by
    rintro _ ⟨v,rfl⟩
    obtain ⟨c,hc⟩ := D.image w i j v
    refine ⟨fun t => c t,?_⟩
    rw [hc]
    exact Finset.sum_attach _ (fun t => c t • ev w t.swap)
  have sz := LinearMap.finrank_range_add_finrank_ker f
  rw [finrank_pi,Fintype.card_coe] at sz
  have := Submodule.finrank_mono sub
  omega

#print axioms cost
#print axioms disjoint
end
end Harborth.Even47.Cells
