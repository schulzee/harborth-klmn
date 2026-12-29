import SplitAllCell
import SplitAllTournament
/-! Lemma 2a, the nonsingular pairing on the two-moment kernel.
Use the derivatives of a kernel vector in the same kernel. -/
namespace Harborth.SplitAll.RankOne
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage Harborth.EvenScalar Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {n : ℕ}
set_option maxHeartbeats 2200000

def row (T : Tournament (Fin n)) (x v : Fin n → K) (j : Fin n) :=
  ∑ i, mask K T i j * (x i + x j)^2 * v i

lemma first (T : Tournament (Fin n)) (x v : Fin n → K) (a b : K)
    (h₀ : ∑ i,v i = 0) (h₂ : ∑ i,x i^2*v i = 0)
    (h : ∀ j, row T x v j = a + b*x j^2) : ∑ i,x i*v i = 0 := by
  have total : ∑ j, row T x v j * v j = 0 := by
    simp only [h,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,h₀,h₂,mul_zero,zero_add]
  let W := fun i j => mask K T i j * x i ^ 2 * v i * v j
  let U := fun i j => mask K T i j * x j ^ 2 * v i * v j
  have eq : (∑ i, ∑ j, (W i j + U j i)) = 0 := by
    rw [← total]
    simp only [row,CharTwo.add_sq,mul_add,add_mul,sum_mul,sum_add_distrib,W,U]
    rw [sum_comm (f:=fun i j => mask K T i j * x i ^ 2 * v i * v j)]
  have off (i j) : W i j + U j i =
      x i^2*v i*v j + (if j = i then (x i*v i)^2 else 0) := by
    by_cases e : j=i
    · subst j
      unfold W U
      rw [if_pos rfl,CharTwo.add_self_eq_zero,show x i^2*v i*v i=(x i*v i)^2 by ring,
        CharTwo.add_self_eq_zero]
    rw [if_neg e,add_zero]
    have m : mask K T i j + mask K T j i = 1 := by
      rw [mask,mask,← tourEntry_add,T.complete _ _ (Ne.symm e),tourEntry_one]
    calc
      _ = (mask K T i j + mask K T j i) * (x i^2*v i*v j) := by unfold W U;ring
      _ = _ := by rw [m,one_mul]
  simp only [off,sum_add_distrib,← mul_sum,h₀,mul_zero,zero_add,sum_ite_eq',mem_univ,if_true] at eq
  exact sq_eq_zero_iff.mp (by rw [CharTwo.sum_sq];exact eq)

lemma nonsingular (T : Tournament (Fin n)) (x v : Fin n → K) (ind : SixColumn.Independent x)
    (a b : K) (h₀ : ∑ i,v i = 0) (h₂ : ∑ i,x i^2*v i = 0)
    (h : ∀ j, row T x v j = a + b*x j^2) : v = 0 := by
  funext k
  change v k = 0
  obtain ⟨D,hD⟩ := ind (fun i => if i = k then 1 else 0)
  have e (i j) : D (mask K T i j) = 0 := by
    rcases (show ∀ x : ZMod 2, x=0 ∨ x=1 by decide) (T.adj i j) with z|z <;>
      simp [mask,z,tourEntry_zero,tourEntry_one]
  have z : ∑ i, x i * D (v i) = 0 := by
    apply first T x (fun i => D (v i)) (D a) (D b)
    · simpa only [map_zero,map_sum] using congrArg D h₀
    · simpa only [map_zero,map_sum,D.leibniz,deriv_square,smul_eq_mul,mul_zero,add_zero] using congrArg D h₂
    intro j
    simpa only [row,map_add,map_sum,D.leibniz,deriv_square,e,smul_eq_mul,mul_zero,zero_add,
      add_zero,mul_comm (D b)] using congrArg D (h j)
  have f := congrArg D (first T x v a b h₀ h₂ h)
  simpa only [map_zero,map_sum,D.leibniz,hD,smul_eq_mul,Finset.sum_add_distrib,z,
    mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true,zero_add] using f
#print axioms nonsingular
end
end Harborth.SplitAll.RankOne
