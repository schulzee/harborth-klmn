import ParallelSmallOddJoint

/-! Local separation for a terminal table. Split the whole coefficient
box into the diagonal classes and multiples of X-Y. -/
namespace Harborth.ParallelSmallOdd
open Harborth.Paper1 Finset Module
noncomputable section
variable {K : Type} [Field K] {d n : ℕ}
abbrev Box (K : Type) (d : ℕ) := BivPoly K d d

def ev (d : ℕ) (x y : K) : Box K d →ₗ[K] K where
  toFun f := evalBiv f x y
  map_add' := by intros; simp only [evalBiv,Pi.add_apply,add_mul,sum_add_distrib]
  map_smul' := by intros; simp only [evalBiv,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum,mul_assoc]

lemma ev_apply (f : Box K d) (x y : K) : ev _ x y f = evalBiv f x y := rfl

def assemble (K : Type) [Field K] (d : ℕ) :
    Box K d × (Fin (2*d+3) → K) →ₗ[K] Box K (d+1) where
  toFun p :=
    (∑ i : Fin (d+1), ∑ j : Fin (d+1), p.1 i j •
      (monoBiv i.succ j.castSucc - monoBiv i.castSucc j.succ)) +
    ∑ k : Fin (2*d+3), p.2 k •
      monoBiv ⟨min k.val (d+1),by omega⟩ ⟨k.val-(d+1),by omega⟩
  map_add' := by intros; simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,add_smul,sum_add_distrib]; abel
  map_smul' := by
    intros
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,RingHom.id_apply,smul_add,smul_sum,
      smul_eq_mul,mul_smul]

lemma assemble_eval (q : Box K d) (c : Fin (2*d+3) → K) (x y : K) :
    ev _ x y (assemble K d (q,c)) = (x-y) * evalBiv q x y +
      ∑ k, c k * (x ^ min k.val (d+1) * y ^ (k.val-(d+1))) := by
  simp only [assemble,LinearMap.coe_mk,AddHom.coe_mk,map_add,map_sum,map_smul,map_sub,smul_eq_mul]
  simp only [ev_apply,evalBiv_monoBiv,Fin.val_succ,Fin.val_castSucc]
  congr 1
  simp only [evalBiv,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [pow_succ,pow_succ]
  ring

lemma diag_eval (q : Box K d) (c : Fin (2*d+3) → K) (x : K) :
    ev _ x x (assemble K d (q,c)) = ∑ k, c k * x ^ k.val := by
  rw [assemble_eval,sub_self,zero_mul,zero_add]
  exact sum_congr rfl fun k _ => by rw [← pow_add,show min k.val (d+1)+(k.val-(d+1)) = k.val by omega]

lemma uni_inj {w : Fin n → K} (hw : Function.Injective w)
    {c : Fin n → K} (a : ∀ i, ∑ k, c k * w i ^ k.val = 0) : c = 0 := by
  by_contra ne
  apply Matrix.det_vandermonde_ne_zero_iff.mpr hw
  apply Matrix.exists_mulVec_eq_zero_iff.mp
  refine ⟨c,ne,?_⟩
  funext i
  simpa only [Matrix.mulVec,dotProduct,Matrix.vandermonde_apply,Pi.zero_apply,mul_comm] using a i

lemma strip {w : Fin (2*d+3) → K} (hw : Function.Injective w)
    {q : Box K d} {c : Fin (2*d+3) → K}
    (a : ∀ i, ev _ (w i) (w i) (assemble K d (q,c)) = 0) : c = 0 := by
  exact uni_inj hw (fun i => (diag_eval _ _ _).symm.trans (a i))

lemma assemble_surj {w : Fin (2*d+3) → K} (hw : Function.Injective w) :
    Function.Surjective (assemble K d) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := assemble K d) ?_).mp
  · apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨q,c⟩ a
    have z : c = 0 := strip hw (q := q) (by intro i; rw [a,map_zero])
    subst c
    have t : q = 0 := by
      apply transitive_detector_nondegenerate (by omega) hw
      intro g
      refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
      have b := assemble_eval q 0 (w i) (w j)
      rw [a,map_zero] at b
      simp only [Pi.zero_apply,zero_mul,sum_const_zero,add_zero] at b
      split
      · rw [mul_assoc _ (w i-w j),← b,mul_zero,zero_mul]
      · rfl
    exact Prod.ext t rfl
  · simp [Box,BivPoly,finrank_pi_fintype]; ring

#print axioms assemble_surj
end
end Harborth.ParallelSmallOdd
