import TwoOdd47PairedSystem
namespace Harborth.TwoOdd47.Paired
open Harborth.ThreeOdd47 Harborth.ThreeOdd47.Mixed Module Finset Matrix LinearMap
noncomputable section
variable {a b n j l m L N : ℕ}
set_option maxHeartbeats 1200000

open Harborth.ThreeOdd47.Slot.Lim (y_ne)
open Harborth.TwoEven47 (recover)

variable (G : B1 a b n) (v c : Fin n)
lemma endpoint (hl : l+L ≤ 2*a+1) (hm : m+N ≤ 2*b+1)
    {f : Coef l m a b (K a b)} (hf : f ∈ supported (idK a b) G c l m)
    (i : Box L N (a+b+1)) :
    (test G v l m L N).mulVecLin f i =
      (∑ p, ∑ q, Mixed.term (idK a b) G c f p q (.inl p) * x p ^ i.1.val *
        y q ^ i.2.1.val * lam (.inl p) ^ i.2.2.val) +
      (∑ q, ∑ p, Mixed.term (idK a b) G c f p q (.inr q) * x p ^ i.1.val *
        y q ^ i.2.1.val * lam (.inr q) ^ i.2.2.val) := by
  rw [hub_test G c v l m L N hl hm]
  change ((test G c l m L N).map (idK a b)).mulVecLin f i = _
  rw [eval_moments]
  conv_rhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun q _ => ?_
  rw [Fintype.sum_sum_type]
  congr 1
  · rw [sum_eq_single p]
    · rfl
    · intro r _ e; rw [off _ _ _ hf _ _ _ (by simpa) (by simp)];simp
    · simp
  · rw [sum_eq_single q]
    · rfl
    · intro r _ e; rw [off _ _ _ hf _ _ _ (by simp) (by simpa)];simp
    · simp

lemma include_pair (hj : j < min a b) {f : Both (Core a b j) → K a b}
    (hf : join a b j f ∈ pairs G j c) : f ∈ sys G v j 1 := by
  let H := f ∘ Sum.inl
  let D := f ∘ Sum.inr
  have hp (p q) : value (idK a b) H p q (.inl p) = x p * value (idK a b) D p q (.inl p) :=
    CharTwo.add_eq_zero.mp (((eval_join f p q (.inl p)).1).symm.trans (vanA _ hf.1.2 p q))
  have hq (p q) : value (idK a b) D p q (.inr q) = (y q)⁻¹ * value (idK a b) H p q (.inr q) := by
    have h : value (idK a b) H p q (.inr q) = y q * value (idK a b) D p q (.inr q) :=
      CharTwo.add_eq_zero.mp (((eval_join f p q (.inr q)).2).symm.trans (vanB _ hf.2.1.2 p q))
    rw [h,inv_mul_cancel_left₀ (y_ne q)]
  have supp : H ∈ supported (idK a b) G c (a-j) (b-j) ∧
      D ∈ supported (idK a b) G c (a-j) (b-j) := by
    have hz (p q r) (e : r ≠ .inl p) (d : r ≠ .inr q)
        (z : G.bit (.inl (p,q)) (Harborth.BasePaper.Pencil.starC c r) = 1) :
        value (idK a b) H p q r = 0 ∧ value (idK a b) D p q r = 0 := by
      have h : value (idK a b) H p q r = x p * value (idK a b) D p q r :=
        CharTwo.add_eq_zero.mp (((eval_join f p q r).1).symm.trans (hf.1.1 p q r e d z))
      have k : value (idK a b) H p q r = y q * value (idK a b) D p q r :=
        CharTwo.add_eq_zero.mp (((eval_join f p q r).2).symm.trans (hf.2.1.1 p q r e d z))
      have t : value (idK a b) D p q r = 0 := by
        apply (mul_eq_zero.mp _).resolve_left (sep_nodes (idK a b) p q)
        rw [idK,RingHom.id_apply,RingHom.id_apply,add_mul,← h,← k,CharTwo.add_self_eq_zero]
      exact ⟨by rw [h,t,mul_zero],t⟩
    exact ⟨fun p q r e d z => (hz p q r e d z).1,fun p q r e d z => (hz p q r e d z).2⟩
  constructor
  · apply mem_ker.mpr
    funext r
    cases r with
    | inl r =>
      refine congrFun (g:=0) (f:=fun i => (mix a b (a-j) (b-j) 1).mulVecLin f (.inl (r.1,i))) ?_ r.2
      apply recover (yin (a:=a)) (by simp [O]; omega)
      intro q
      have e : value (idK a b) H r.1 q (.inl r.1) +
          x r.1 * value (idK a b) D r.1 q (.inl r.1) = 0 := CharTwo.add_eq_zero.mpr (hp _ _)
      rw [← e]
      simp only [mix,mulVecLin_apply,mulVec,dotProduct,zeroA,of_apply,sum_mul]
      rw [sum_comm]
      simp [value,H,D,ite_mul,mul_ite,mul_sum]
      congr 1 <;> apply sum_congr rfl <;> intros <;> ring
    | inr r =>
      refine congrFun (g:=0) (f:=fun i => (mix a b (a-j) (b-j) 1).mulVecLin f (.inr (r.1,i))) ?_ r.2
      apply recover (xin (h:=b)) (by simp [O]; omega)
      intro p
      have e : (y r.1)⁻¹ * value (idK a b) H p r.1 (.inr r.1) +
          value (idK a b) D p r.1 (.inr r.1) = 0 := CharTwo.add_eq_zero.mpr (hq _ _).symm
      rw [← e]
      simp only [mix,mulVecLin_apply,mulVec,dotProduct,zeroB,of_apply,sum_mul]
      rw [sum_comm]
      simp [value,H,D,ite_mul,mul_ite,mul_sum]
      congr 1 <;> apply sum_congr rfl <;> intros <;> ring
  let U := fun z : O a × Fin (b+(j+1)) => ∑ q, Mixed.term (idK a b) G c D z.1 q (.inl z.1) * y q ^ z.2.val
  let V := fun z : O b × Fin (a+(j+1)) => ∑ p, Mixed.term (idK a b) G c H p z.1 (.inr z.1) * x p ^ z.2.val
  refine ⟨Sum.elim V U,?_⟩
  funext i
  rcases i with i|i
  · simp only [moments,dual,mulVecLin_apply,fromBlocks_mulVec,Sum.elim_inl,Pi.add_apply,zero_mulVec,add_zero]
    rw [add_comm]
    change _ = (test G v _ _ _ _).mulVecLin H i
    rw [endpoint G v c (by omega) (by omega) supp.1]
    simp only [mulVec,dotProduct,transpose_apply,zeroA,zeroB,of_apply,
      Fintype.sum_prod_type,ite_mul,mul_ite,zero_mul,mul_zero,Function.comp_apply,
      Sum.elim_inr,Sum.elim_inl,one_mul,U,V,mul_sum]
    congr 1 <;> apply sum_congr rfl <;> intros <;>
      simp [Mixed.term,hp] <;> apply sum_congr rfl <;> intros <;> ring
  · simp only [moments,dual,mulVecLin_apply,fromBlocks_mulVec,Sum.elim_inr,Pi.add_apply,zero_mulVec,zero_add]
    rw [add_comm]
    change _ = (test G v _ _ _ _).mulVecLin D i
    rw [endpoint G v c (by omega) (by omega) supp.2]
    simp only [mulVec,dotProduct,transpose_apply,zeroA,zeroB,of_apply,
      Fintype.sum_prod_type,ite_mul,mul_ite,zero_mul,mul_zero,Function.comp_apply,
      Sum.elim_inr,Sum.elim_inl,one_mul,U,V,mul_sum]
    congr 1 <;> apply sum_congr rfl <;> intros <;>
      simp [Mixed.term,hq] <;> apply sum_congr rfl <;> intros <;> ring

lemma lower (hj : j < min a b) : s G j ≤ finrank (K a b) (sys G v j 1) := by
  have h : (⨆ c, pairs G j c) ≤ (sys G v j 1).map (join a b j) := by
    apply iSup_le
    intro c f hf
    have h : f ∈ LinearMap.range (join a b j) := by
      rw [presentation hj]
      exact mem_ker.mpr (sub_eq_zero.mpr hf.2.2)
    obtain ⟨u,rfl⟩ := h
    exact ⟨u,include_pair G v c hj hf,rfl⟩
  unfold s
  exact_mod_cast (Submodule.finrank_mono h).trans (Submodule.finrank_map_le _ _)

#print axioms lower
end
end Harborth.TwoOdd47.Paired



