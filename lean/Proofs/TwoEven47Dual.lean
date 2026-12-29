import TwoEven47Mirror
import TwoEven47Charges
namespace Harborth.TwoEven47
open Harborth.EvenStage.Positive.Filtration Module Polynomial Finset
open scoped Matrix
noncomputable section
variable {K α : Type} [Field K] [Fintype α] {n t : ℕ}
variable (y : Fin n → K)

omit [Fintype α] in
theorem rect_nullity (M : Fin n → (α → K) →ₗ[K] (α → K))
    (hy : Function.Injective y) (ht : t ≤ n) :
    nullity y M t (n-t) = D y (fun i => graph (M i)) t := by
  have proj : (LinearMap.ker (moments y M t (n-t))).map (box K α t).subtype =
      (space y (fun i => graph (M i)) t).map left := by
    refine le_antisymm (projection y M hy le_rfl (by omega)) ?_
    rintro _ ⟨p,hp,rfl⟩
    obtain ⟨b,g⟩ := mem_space.mp hp
    let q : box K α t := ⟨left p,mem_box.mpr fun a => mem_box.mp b (.inl a)⟩
    refine ⟨q,LinearMap.mem_ker.mpr ?_,rfl⟩
    funext u a
    apply (moment_iff_fin hy (fun i => M i (ev (y i) q.val) a) (n-t)).mpr _ u.val u.isLt
    refine ⟨p (.inr a),?_,fun i => ?_⟩
    · rw [Nat.sub_sub_self ht]
      exact mem_box.mp b _
    exact (congrFun ((graph_mem _).mp (g i)) a).symm
  have h := (LinearEquiv.ofInjective _ (left_injective y M hy ht)).finrank_eq
  rw [LinearMap.range_domRestrict,← proj,Submodule.finrank_map_subtype_eq] at h
  exact congrArg Int.ofNat h.symm

variable (M : Fin n → Matrix α α K)
def graphs := fun i => graph (M i).mulVecLin
def dualGraphs := fun i => graph (M i)ᵀ.mulVecLin

theorem dual_dim (hy : Function.Injective y) (ht : t ≤ n) :
    D y (dualGraphs M) t = (2*(t:ℤ)-n)*Fintype.card α + D y (graphs M) (n-t) := by
  unfold dualGraphs graphs
  rw [← rect_nullity y _ hy ht,← rect_nullity y _ hy (Nat.sub_le n t),
    Nat.sub_sub_self ht,matrix_nullity,matrix_nullity,mirror,Matrix.rank_transpose,
    Int.natCast_sub ht]
  ring

variable [Infinite K]
theorem degree_sums (hy : Function.Injective y) :
    ∑ e ∈ range (n+1), w (D y (graphs M)) e = 2*Fintype.card α ∧
    ∑ e ∈ range (n+1), (e:ℤ)*w (D y (graphs M)) e = n*(Fintype.card α : ℤ) := by
  have top := gain_top y (graphs M)
  rw [Fintype.card_fin,Fintype.card_sum,Nat.cast_add,← two_mul] at top
  change k (D y (graphs M)) n = 2 * (Fintype.card α:ℤ) at top
  have last : D y (graphs M) n = n*(Fintype.card α : ℤ) := by
    have h := space_dim hy (graphs M)
    rw [Fintype.card_fin] at h
    have q (i : Fin n) : finrank K (graphs M i) = Fintype.card α := graph_dim (M i).mulVecLin
    simp only [D,h,q,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,Nat.cast_mul]
  rw [sum_w,sum_ew _ (D_zero y _),top,last]
  exact ⟨rfl,by ring⟩

theorem dual_list (hy : Function.Injective y) (ht : t ≤ n) :
    D y (dualGraphs M) t =
      ∑ e ∈ range (n+1), max ((t:ℤ)-(n-e:ℤ)) 0 * w (D y (graphs M)) e := by
  obtain ⟨mass,first⟩ := degree_sums y M hy
  have split (e : ℕ) :
      max ((t:ℤ)-(n-e:ℤ)) 0 = max (((n-t:ℕ):ℤ)-e) 0 + (t-n:ℤ) + e := by omega
  simp_rw [split,add_mul,sum_add_distrib,← mul_sum,mass,first]
  rw [← reconstruct_D _ (D_zero y _) (Nat.sub_le n t),dual_dim y M hy ht]
  ring

theorem list_cost (hy : Function.Injective y) (ht : t ≤ n/2) :
    cost n (w (D y (graphs M))) t =
      D y (graphs M) (n/2-t) + D y (dualGraphs M) (n/2-t) := by
  rw [dual_list y M hy (by omega),reconstruct_D _ (D_zero y _) (show n/2-t ≤ n by omega),
    ← sum_add_distrib]
  simp only [cost,charge,Int.natCast_sub ht,add_mul]

#print axioms dual_dim
#print axioms dual_list
#print axioms list_cost
end
end Harborth.TwoEven47
