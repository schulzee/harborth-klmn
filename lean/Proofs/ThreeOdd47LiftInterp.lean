import ThreeOdd47LiftEdgeB
namespace Harborth.ThreeOdd47.Slot.Lim
open Finset Matrix Module LinearMap
open Harborth.Even47 (F weight)
open Harborth.EvenStage.OrderOne.Shift Harborth.SplitAll Harborth.Even47.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

open Polynomial

lemma span_split {P Q : Pred} {D : Poly a b}
    (h : D ∈ span a b (fun x y s t => P x y s t ∨ Q x y s t)) :
    ∃ A ∈ span a b P, ∃ B ∈ span a b Q, D = A+B := by
  have r : span a b (fun x y s t => P x y s t ∨ Q x y s t) ≤ span a b P ⊔ span a b Q := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,y,s,t,h|h,rfl⟩
    · exact Submodule.mem_sup_left (mono_mem h)
    exact Submodule.mem_sup_right (mono_mem h)
  obtain ⟨A,ha,B,hb,he⟩ := Submodule.mem_sup.mp (r h)
  exact ⟨A,ha,B,hb,he.symm⟩

lemma vals {Z : Type} [Field Z] {u : O a → Z} (hu : Function.Injective u) (g : O a → Z) :
    ∃ c : O a → Z, ∀ p, g p = ∑ i, c i * u p ^ i.val := by
  let D : Matrix (O a) (O a) Z := Matrix.of fun p i => u p ^ i.val
  have inj : Function.Injective Dᵀ.mulVecLin := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hu
    intro i
    simp_rw [mul_comm (f _)]
    exact congrFun hf i
  have full : LinearMap.range D.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    change D.rank = _
    rw [← rank_transpose,Matrix.rank,finrank_range_of_inj inj]
  obtain ⟨c,hc⟩ := LinearMap.range_eq_top.mp full g
  refine ⟨c,fun p => ?_⟩
  rw [← hc]
  simp only [D,mulVecLin_apply,mulVec,dotProduct,of_apply]
  exact sum_congr rfl fun i _ => mul_comm (u p ^ i.val) (c i)

lemma eval_edgeA (D : Poly a b) (p : O a) (q t : O b) :
    atPair (p,q) (p,t) D = (edgeA p q D).eval (y t) := by
  have he : (Polynomial.aeval (y (a:=a) t)).comp (edgeA p q) =
      MvPolynomial.aeval ![x p,y q,x p,y t] := by
    ext i;fin_cases i <;> simp [edgeA]
  have eq := DFunLike.congr_fun he D
  simpa only [atPair,AlgHom.toLinearMap_apply,AlgHom.comp_apply,Polynomial.coe_aeval_eq_eval] using eq.symm

lemma lowA {D : Poly a b} (h : D ∈ span a b (fun _ _ _ t => t<b)) (p : O a) (q : O b) :
    (edgeA p q D).coeff b = 0 := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨e,g,h,d,hd,rfl⟩ := h
    rw [edgeA_mono,coeff_C_mul_X_pow,if_neg (by omega)]
  | zero => simp
  | add _ _ _ _ i k => rw [map_add,coeff_add,i,k,add_zero]
  | smul r _ _ i => rw [map_smul,coeff_smul,i,smul_zero]

lemma pureA {D : Poly a b} (h : D ∈ span a b (fun _ _ _ t => t=b)) (p : O a) (q : O b) :
    edgeA p q D = C ((edgeA p q D).coeff b) * X ^ b := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨e,g,h,d,rfl,rfl⟩ := h
    rw [edgeA_mono,coeff_C_mul_X_pow,if_pos rfl]
  | zero => simp
  | add _ _ _ _ i k => rw [map_add,coeff_add,map_add,add_mul,← i,← k]
  | smul r _ _ i =>
    rw [map_smul,coeff_smul,smul_eq_mul,map_mul,mul_assoc,← i,Algebra.smul_def,algebraMap_eq]

lemma interpA (ha : 2 ≤ a) {D : Poly a b}
    (h : D ∈ span a b (fun _ y _ t => y+j < b ∧ t<b)) :
    ∃ R ∈ span a b (fun x y s t => x≤a+1 ∧ y+j < b ∧ s<a ∧ t<b),
      ∀ p q, edgeA p q D = edgeA p q R := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨e,g,h,d,⟨hg,hd⟩,rfl⟩ := h
    obtain ⟨c,hc⟩ := vals (xin (a:=a) (h:=b)) (fun p => x p ^ e * x p ^ h)
    refine ⟨∑ i, c i • mono (min i.val (a+1)) g (i.val-(a+1)) d, ?_, ?_⟩
    · apply Submodule.sum_mem;intro i _
      exact Submodule.smul_mem _ _ (mono_mem (by have h : i.val < 2*a+1 := i.isLt;omega))
    intro p q
    rw [edgeA_mono,show x p^e * y q^g * x p^h = (x p^e * x p^h) * y q^g by ring,hc p]
    simp only [sum_mul,map_sum,map_smul,edgeA_mono]
    apply sum_congr rfl;intro i _
    simp only [Algebra.smul_def,algebraMap_eq,map_mul,map_pow]
    have ep := pow_add (C (x (h:=b) p)) (min i.val (a+1)) (i.val-(a+1))
    rw [show min i.val (a+1) + (i.val-(a+1)) = i.val by omega] at ep
    rw [ep];ring
  | zero => exact ⟨0,Submodule.zero_mem _,fun _ _ => rfl⟩
  | add _ _ _ _ i k =>
    obtain ⟨A,hA,a⟩ := i
    obtain ⟨B,hB,b⟩ := k
    exact ⟨_,Submodule.add_mem _ hA hB,fun p q => by rw [map_add,map_add,a,b]⟩
  | smul r _ _ i =>
    obtain ⟨A,hA,a⟩ := i
    exact ⟨_,Submodule.smul_mem _ r hA,fun p q => by rw [map_smul,map_smul,a]⟩
#print axioms interpA

lemma eval_edgeB (D : Poly a b) (p t : O a) (q : O b) :
    atPair (p,q) (t,q) D = (edgeB p q D).eval (x t) := by
  have he : (Polynomial.aeval (x (h:=b) t)).comp (edgeB p q) =
      MvPolynomial.aeval ![x p,y q,x t,y q] := by
    ext i;fin_cases i <;> simp [edgeB]
  have eq := DFunLike.congr_fun he D
  simpa only [atPair,AlgHom.toLinearMap_apply,AlgHom.comp_apply,Polynomial.coe_aeval_eq_eval] using eq.symm

lemma lowB {D : Poly a b} (h : D ∈ span a b (fun _ _ s _ => s<a)) (p : O a) (q : O b) :
    (edgeB p q D).coeff a = 0 := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨e,g,h,d,hd,rfl⟩ := h
    rw [edgeB_mono,coeff_C_mul_X_pow,if_neg (by omega)]
  | zero => simp
  | add _ _ _ _ i k => rw [map_add,coeff_add,i,k,add_zero]
  | smul r _ _ i => rw [map_smul,coeff_smul,i,smul_zero]

lemma pureB {D : Poly a b} (h : D ∈ span a b (fun _ _ s _ => s=a)) (p : O a) (q : O b) :
    edgeB p q D = C ((edgeB p q D).coeff a) * X ^ a := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨e,g,h,d,rfl,rfl⟩ := h
    rw [edgeB_mono,coeff_C_mul_X_pow,if_pos rfl]
  | zero => simp
  | add _ _ _ _ i k => rw [map_add,coeff_add,map_add,add_mul,← i,← k]
  | smul r _ _ i =>
    rw [map_smul,coeff_smul,smul_eq_mul,map_mul,mul_assoc,← i,Algebra.smul_def,algebraMap_eq]

lemma interpB (hb : 2 ≤ b) {D : Poly a b}
    (h : D ∈ span a b (fun x _ s _ => x+j < a ∧ s<a)) :
    ∃ R ∈ span a b (fun x y s t => y≤b+1 ∧ x+j < a ∧ t<b ∧ s<a),
      ∀ p q, edgeB p q D = edgeB p q R := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨e,g,h,d,⟨hg,hd⟩,rfl⟩ := h
    obtain ⟨c,hc⟩ := vals (yin (a:=a) (h:=b)) (fun q => y q ^ g * y q ^ d)
    refine ⟨∑ i, c i • mono e (min i.val (b+1)) h (i.val-(b+1)), ?_, ?_⟩
    · apply Submodule.sum_mem;intro i _
      exact Submodule.smul_mem _ _ (mono_mem (by have h : i.val < 2*b+1 := i.isLt;omega))
    intro p q
    rw [edgeB_mono,show x p^e * y q^g * y q^d = (y q^g * y q^d) * x p^e by ring,hc q]
    simp only [sum_mul,map_sum,map_smul,edgeB_mono]
    apply sum_congr rfl;intro i _
    simp only [Algebra.smul_def,algebraMap_eq,map_mul,map_pow]
    have ep := pow_add (C (y (a:=a) q)) (min i.val (b+1)) (i.val-(b+1))
    rw [show min i.val (b+1) + (i.val-(b+1)) = i.val by omega] at ep
    rw [ep];ring
  | zero => exact ⟨0,Submodule.zero_mem _,fun _ _ => rfl⟩
  | add _ _ _ _ i k =>
    obtain ⟨A,hA,a⟩ := i
    obtain ⟨B,hB,b⟩ := k
    exact ⟨_,Submodule.add_mem _ hA hB,fun p q => by rw [map_add,map_add,a,b]⟩
  | smul r _ _ i =>
    obtain ⟨A,hA,a⟩ := i
    exact ⟨_,Submodule.smul_mem _ r hA,fun p q => by rw [map_smul,map_smul,a]⟩
#print axioms interpB
