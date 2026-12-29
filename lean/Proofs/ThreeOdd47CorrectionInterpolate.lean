import ThreeOdd47Correction
import ThreeOdd47ZeroTests
import ThreeOdd47TransferTests
namespace Harborth.ThreeOdd47.Slot.Lim
open Finset
noncomputable section
variable {a b i j k g h : ℕ} {G : B1 a b 1} {S T : Tail a b}
set_option maxHeartbeats 1200000

open Matrix Module LinearMap

theorem powers {Z : Type} [Field Z] {u : O a → Z} (hu : Function.Injective u)
    (n : ℕ) : ∃ c : O a → Z, ∀ p, u p ^ n = ∑ i, c i * u p ^ i.val := by
  let W : Matrix (O a) (O a) Z := Matrix.of fun p i => u p ^ i.val
  have inj : Function.Injective Wᵀ.mulVecLin := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hu
    intro j
    have e := congrFun hf j
    simp only [mulVecLin_apply,mulVec,dotProduct,transpose_apply,W,of_apply,Pi.zero_apply] at e
    rw [← e]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have full : LinearMap.range W.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    change W.rank = _
    rw [← rank_transpose,Matrix.rank,finrank_range_of_inj inj]
  obtain ⟨c,hc⟩ := LinearMap.range_eq_top.mp full (fun p => u p ^ n)
  refine ⟨c,fun p => ?_⟩
  have e := congrFun hc p
  rw [← show W.mulVecLin c p = u p ^ n from e]
  simp only [mulVecLin_apply,mulVec,dotProduct,W,of_apply]
  apply sum_congr rfl;intro i _; exact mul_comm _ _

theorem replaceA (hb : 2 ≤ b) (u n s : ℕ) :
    ∃ D ∈ span a b (fun x y r t => x=u ∧ y ≤ b+1 ∧ r=s ∧ t<b),
      ∀ p q r, atPair (p,q) (r,q) D = x p ^ u * y q ^ n * x r ^ s := by
  obtain ⟨c,hc⟩ := powers (yin (a:=a) (h:=b)) n
  refine ⟨∑ i, c i • mono u (min i.val (b+1)) s (i.val-(b+1)),?_,?_⟩
  · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (mono_mem (by omega))
  intro p q r
  rw [map_sum,hc,mul_sum,sum_mul]
  apply sum_congr rfl
  intro i _
  simp only [map_smul,at_mono,smul_eq_mul]
  conv_rhs => rw [show i.val = min i.val (b+1)+(i.val-(b+1)) by omega,pow_add]
  ring

theorem replaceB (ha : 2 ≤ a) (u n t : ℕ) :
    ∃ D ∈ span a b (fun x y s r => y=u ∧ x ≤ a+1 ∧ r=t ∧ s<a),
      ∀ p q r, atPair (p,q) (p,r) D = x p ^ n * y q ^ u * y r ^ t := by
  obtain ⟨c,hc⟩ := powers (xin (a:=a) (h:=b)) n
  refine ⟨∑ i, c i • mono (min i.val (a+1)) u (i.val-(a+1)) t,?_,?_⟩
  · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (mono_mem (by omega))
  intro p q r
  rw [map_sum,hc,sum_mul,sum_mul]
  apply sum_congr rfl
  intro i _
  simp only [map_smul,at_mono,smul_eq_mul]
  conv_rhs => rw [show i.val = min i.val (a+1)+(i.val-(a+1)) by omega,pow_add]
  ring

#print axioms replaceA
#print axioms replaceB
end
end Harborth.ThreeOdd47.Slot.Lim
