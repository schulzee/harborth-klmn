import SplitAllAnnihilator
import SplitAllBasis
namespace Harborth.SplitAll.RankOne
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage Finset Matrix Module
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {n m k : ℕ}
set_option maxHeartbeats 2200000

def H (x : Fin n → K) (V : Matrix (Fin n) (Fin m) K) :=
  ∀ i, (∑ j,V j i) = 0 ∧ (∑ j,x j^2*V j i) = 0

lemma line_zero (x : Fin n → K) (hx : Function.Injective x) (hn : 2 ≤ n)
    (a b : K) (h : ∀ j, a + b*x j^2 = 0) : a = 0 ∧ b = 0 := by
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have ne : x i ≠ x j := fun e => (by simp [i,j,Fin.ext_iff] : i ≠ j) (hx e)
  have eq := add_left_cancel ((h i).trans (h j).symm)
  by_cases z : b = 0
  · exact ⟨by simpa [z] using h i,z⟩
  have e := mul_left_cancel₀ z eq
  exact (ne (sub_eq_zero.mp (sq_eq_zero_iff.mp (by rw [CharTwo.sub_eq_add,CharTwo.add_sq,e,CharTwo.add_self_eq_zero])))).elim

def extend (T : Tournament (Fin n)) (x : Fin n → K) (V : Matrix (Fin n) (Fin m) K) :
    ((Fin m → K) × K × K) →ₗ[K] (Fin n → K) where
  toFun u j := row T x (V *ᵥ u.1) j + (u.2.1 + u.2.2 * x j^2)
  map_add' := by
    intros; funext j
    simp only [Prod.fst_add,Prod.snd_add,mulVec_add,row,Pi.add_apply,mul_add,sum_add_distrib]
    ring
  map_smul' := by
    intros; funext j
    simp only [Prod.smul_fst,Prod.smul_snd,mulVec_smul,row,Pi.smul_apply,smul_eq_mul,
      mul_add,mul_sum,RingHom.id_apply]
    simp only [mul_left_comm]
    ring

theorem bound (T : Tournament (Fin n)) (x : Fin n → K) (hx : Function.Injective x)
    (hn : 2 ≤ n) (ind : SixColumn.Independent x)
    (V : Matrix (Fin n) (Fin m) K) (W : Matrix (Fin n) (Fin k) K)
    (iv : Function.Injective V.mulVec) (iw : Function.Injective W.mulVec)
    (hv : H x V) (hw : H x W)
    (ortho : ∀ p q, (∑ j, W j q * row T x (fun i => V i p) j) = 0) :
    m+k+2 ≤ n := by
  have inj : Function.Injective (extend T x V) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨v,a,b⟩ eq
    have val (j) : row T x (V *ᵥ v) j + (a + b * x j^2) = 0 := congrFun eq j
    have vz : V *ᵥ v = 0 := by
      apply nonsingular T x _ ind a b
      · simp only [mulVec,dotProduct]
        rw [sum_comm]
        simp [← sum_mul,fun p => (hv p).1]
      · simp only [mulVec,dotProduct,mul_sum,← mul_assoc]
        rw [sum_comm]
        simp [← sum_mul,fun p => (hv p).2]
      intro j
      exact (eq_neg_of_add_eq_zero_left (val j)).trans (CharTwo.neg_eq _)
    have ab := line_zero x hx hn a b (fun j => by simpa [vz,row] using val j)
    have v0 : v = 0 := iv (vz.trans (mulVec_zero V).symm)
    rw [v0,ab.1,ab.2]; rfl
  have ann (u) : extend T x V u ∈ LinearMap.ker Wᵀ.mulVecLin := by
    apply LinearMap.mem_ker.mpr
    funext q
    change (∑ j, W j q * (row T x (V *ᵥ u.1) j + (u.2.1+u.2.2*x j^2))) = 0
    simp only [mul_add,sum_add_distrib,← sum_mul,(hw q).1,zero_mul,zero_add]
    have e : (∑ j, W j q * (u.2.2*x j^2)) = 0 := by
      rw [← mul_zero u.2.2,← (hw q).2,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [e,add_zero]
    simp only [row,mulVec,dotProduct,mul_sum]
    rw [sum_comm_cycle]
    refine sum_eq_zero fun p _ => ?_
    rw [← zero_mul (u.1 p),← ortho p q]
    simp only [row,sum_mul,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have le := LinearMap.finrank_le_finrank_of_injective
    (show Function.Injective ((extend T x V).codRestrict _ ann) from
      fun _ _ h => inj (congrArg Subtype.val h))
  obtain ⟨R,rw'⟩ := Select.left W iw
  have surj : Function.Surjective Wᵀ.mulVecLin := by
    intro z
    refine ⟨Rᵀ *ᵥ z,?_⟩
    rw [mulVecLin_apply,mulVec_mulVec,← transpose_mul,rw',transpose_one,one_mulVec]
  have rk := Wᵀ.mulVecLin.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr surj,finrank_top] at rk
  simp only [Module.finrank_prod,Module.finrank_pi,Module.finrank_self,Fintype.card_fin] at le rk
  omega
#print axioms bound
end
end Harborth.SplitAll.RankOne
