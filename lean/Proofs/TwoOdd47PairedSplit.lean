import TwoOdd47Pairs
/-! Equal diagonals are parametrized by (H+xD,H+yD). -/
namespace Harborth.TwoOdd47.Paired
open Harborth.ThreeOdd47 Harborth.ThreeOdd47.Mixed Module Finset Matrix LinearMap
noncomputable section
variable {a b n j l m L N : ℕ}
set_option maxHeartbeats 1200000

abbrev Core (a b j : ℕ) := Box (a-j) (b-j) (a+b+1)
abbrev Both (I : Type) := I ⊕ I
abbrev idK (a b : ℕ) := RingHom.id (K a b)
def push {I J : Type} [Fintype I] [DecidableEq J] (r : I → J)
    (f : I → K a b) : J → K a b := ∑ i, Pi.single (r i) (f i)
def ax (e : Fin 2) (i : Core a b j) : SideA a b j :=
  (⟨i.1.val+e.val,by omega⟩,i.2)
def by' (e : Fin 2) (i : Core a b j) : SideB a b j :=
  (i.1,⟨i.2.1.val+e.val,by omega⟩,i.2.2)
def join (a b j : ℕ) :
    (Both (Core a b j) → K a b) →ₗ[K a b] (PairIndex a b j → K a b) where
  toFun f := Sum.elim
    (push (ax 0) (f ∘ Sum.inl) + push (ax 1) (f ∘ Sum.inr))
    (push (by' 0) (f ∘ Sum.inl) + push (by' 1) (f ∘ Sum.inr))
  map_add' := by
    intros; funext i; cases i <;> simp [push,Pi.single_add,sum_add_distrib] <;> abel
  map_smul' := by
    intros; funext i; cases i <;> simp [push,Finset.sum_apply,Pi.single_apply,mul_sum,mul_add,mul_ite]

lemma eval_join (f : Both (Core a b j) → K a b) (p q r) :
    value (idK a b) (join a b j f ∘ Sum.inl) p q r =
      value (idK a b) (f ∘ Sum.inl) p q r + x p * value (idK a b) (f ∘ Sum.inr) p q r ∧
    value (idK a b) (join a b j f ∘ Sum.inr) p q r =
      value (idK a b) (f ∘ Sum.inl) p q r + y q * value (idK a b) (f ∘ Sum.inr) p q r := by
  constructor <;>
    simp only [join,push,value,LinearMap.coe_mk,AddHom.coe_mk,Function.comp_apply,Sum.elim_inl,
      Sum.elim_inr,Pi.add_apply,Finset.sum_apply,add_mul,sum_add_distrib,sum_mul] <;>
    congr 1 <;> rw [sum_comm] <;>
    simp [Pi.single_apply,ite_mul,ax,by',pow_succ,mul_sum] <;>
    apply sum_congr rfl <;> intros <;> ring

def diff (a b j : ℕ) : (PairIndex a b j → K a b) →ₗ[K a b] (Trace (a+b+1) j → K a b) where
  toFun f := traceA _ a b j (f ∘ Sum.inl) - traceB _ a b j (f ∘ Sum.inr)
  map_add' f g := by
    change traceA _ a b j (f ∘ Sum.inl + g ∘ Sum.inl) -
      traceB _ a b j (f ∘ Sum.inr + g ∘ Sum.inr) = _
    rw [map_add,map_add]; abel
  map_smul' c f := by
    change traceA _ a b j (c • (f ∘ Sum.inl)) - traceB _ a b j (c • (f ∘ Sum.inr)) = _
    rw [map_smul,map_smul,smul_sub,RingHom.id_apply]

lemma presentation (hj : j < min a b) : LinearMap.range (join a b j) = ker (diff a b j) := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨f,rfl⟩
    apply mem_ker.mpr
    apply sub_eq_zero.mpr
    have e (s : Fin 2) (i : Core a b j) :
        collapse (show a+1+b=a+b+1 by omega) (ax s i) =
        collapse (show a+(b+1)=a+b+1 by omega) (by' s i) := by
      refine Prod.ext ?_ rfl
      apply Fin.ext
      simp only [collapse,ax,by']; omega
    change traceA _ a b j (push (ax 0) (f ∘ Sum.inl) + push (ax 1) (f ∘ Sum.inr)) =
      traceB _ a b j (push (by' 0) (f ∘ Sum.inl) + push (by' 1) (f ∘ Sum.inr))
    simp only [traceA,traceB,push,map_add,map_sum,trace_single,e]
  have hi : Function.Injective (join a b j) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    have van (p q r) := eval_join f p q r
    simp only [hf,show (0 : PairIndex a b j → K a b) ∘ Sum.inl = (0 : SideA a b j → K a b) from rfl,
      show (0 : PairIndex a b j → K a b) ∘ Sum.inr = (0 : SideB a b j → K a b) from rfl] at van
    have z {u v} (p q r) : value (idK a b) (0 : Coef u v a b (K a b)) p q r = 0 := by simp [value]
    simp only [z] at van
    have d : f ∘ Sum.inr = 0 := by
      apply values_inj (idK a b) (by omega) (by omega)
      intro p q r
      apply (mul_eq_zero.mp _).resolve_left (sep_nodes (idK a b) p q)
      rw [idK,RingHom.id_apply,RingHom.id_apply,add_mul,add_left_cancel ((van p q r).1.symm.trans (van p q r).2),CharTwo.add_self_eq_zero]
    have h : f ∘ Sum.inl = 0 := by
      apply values_inj (idK a b) (by omega) (by omega)
      intro p q r
      simpa only [d,z,mul_zero,add_zero] using (van p q r).1.symm
    funext i
    cases i with
    | inl i => exact congrFun h i
    | inr i => exact congrFun d i
  have sur : Function.Surjective (diff a b j) := by
    intro f
    obtain ⟨u,hu⟩ := trace_surj (Z:=K a b) (show a+1+b=a+b+1 by omega) (j:=j) (by omega) f
    refine ⟨Sum.elim u 0,?_⟩
    change traceMap _ j _ u - traceB _ a b j 0 = _
    rw [map_zero,sub_zero,hu]
  have e := (diff a b j).finrank_range_add_finrank_ker
  rw [range_eq_top.mpr sur,finrank_top,finrank_pi,finrank_pi] at e
  rw [finrank_range_of_inj hi,finrank_pi]
  have eq : Fintype.card (PairIndex a b j) =
      Fintype.card (Trace (a+b+1) j) + Fintype.card (Both (Core a b j)) := by
    simp only [PairIndex,SideA,SideB,Box,Trace,Both,Core,Fintype.card_prod,Fintype.card_fin,Fintype.card_sum]
    rw [show a+1-j=a-j+1 by omega,show b+1-j=b-j+1 by omega,
      show a+b+1-1-2*j=a-j+(b-j) by omega];ring
  exact le_of_eq (Nat.add_left_cancel (e.trans eq))

#print axioms presentation
end
end Harborth.TwoOdd47.Paired

