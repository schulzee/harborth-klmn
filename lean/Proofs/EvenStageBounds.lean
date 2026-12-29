import EvenStageOrient

namespace Harborth.EvenStage.OrderOne
open Harborth.Paper1 Harborth.Two Polynomial
noncomputable section
variable {K : Type} [Field K] {a d N : ℕ} {P : Table K d d}

def topArray (a : ℕ) (P : Table K d d) : Strip K a d := fun q e h =>
  if eq : q.val < d+1 then coeff P (Fin.last d) e ⟨q,eq⟩ h else 0

lemma Caps.top_support (cap : Caps a N P) (q : Fin (2*d)) (e h : Fin a)
    (ne : topArray a P q e h ≠ 0) :
    q.val+2 ≤ d ∧ e.val+2 ≤ a ∧ h.val+3 ≤ a := by
  unfold topArray at ne
  split at ne
  · rename_i hit
    have c := cap (Fin.last d) e ⟨q,hit⟩ h ne
    simp at c
    omega
  contradiction

lemma Caps.strip (cap : Caps a N P) (hd : 2 ≤ d) (s v y : K) :
    (∑ g, ((P (Fin.last d) g).eval (C y)).eval s * v^g.val) =
    stripValue (topArray a P) s v y := by
  let inj : Fin (d+1) → Fin (2*d) := Fin.castLE (by omega)
  have hi : Function.Injective inj := fun _ _ eq => Fin.ext (congrArg (Fin.val (n:=2*d)) eq)
  apply Fintype.sum_of_injective inj hi
  · intro q hq
    have ne : ¬ q.val < d+1 := fun e => hq ⟨⟨_,e⟩,rfl⟩
    simp [topArray,ne]
  intro g
  rw [cap.at_pair,Finset.sum_mul]
  symm
  apply Fintype.sum_of_injective Fin.castSucc (Fin.castSucc_injective a)
  · intro e he
    have ne : ¬ e.val < a := fun z => he ⟨⟨_,z⟩,rfl⟩
    rw [Finset.sum_mul]
    refine Finset.sum_eq_zero fun h _ => ?_
    have z : coeff P (Fin.last d) e g h = 0 := by
      by_contra bad
      have c := cap _ _ _ _ bad
      simp at c
      omega
    rw [z,zero_mul,zero_mul,zero_mul]
  intro e
  rw [Finset.sum_mul]
  apply Fintype.sum_of_injective Fin.castSucc (Fin.castSucc_injective a)
  · intro h hh
    have ne : ¬ h.val < a := fun z => hh ⟨⟨_,z⟩,rfl⟩
    have z : coeff P (Fin.last d) e g h = 0 := by
      by_contra bad
      have c := cap _ _ _ _ bad
      simp at c
      omega
    rw [Fin.val_castSucc,z,zero_mul,zero_mul,zero_mul]
  intro h
  simp only [topArray,inj,Fin.val_castLE,Fin.val_castSucc,dif_pos g.isLt,Fin.eta]
  ring

lemma Caps.N_le (cap : Caps a N P) (ne : P ≠ 0) : N ≤ a := by
  by_contra z
  apply ne
  funext f g
  change P f g = 0
  ext h e
  rw [coeff_zero,coeff_zero]
  by_contra bad
  have c := cap f e g h bad
  omega

theorem Caps.toBounds (cap : Caps a N P) (hd : 2 ≤ d) (ne : P ≠ 0) :
    Bounds N (topArray a P) (W P) := by
  refine ⟨?_,?_,cap.top_support⟩
  · intro u v y
    let B (m : Pair a d) := C (arr a P m * u^m.1.1.val * v^m.2.1.val * y^m.2.2.val) * X^m.1.2.val
    refine ⟨∑ m, B m,?_,?_⟩
    · have n := cap.N_le ne
      suffices (∑ m, B m).natDegree ≤ a-N by omega
      apply natDegree_sum_le_of_forall_le
      intro m _
      by_cases z : arr a P m = 0
      · simp [B,z]
      have b := cap m.1.1 m.1.2 m.2.1 m.2.2 z
      exact (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (by omega))
    · intro s
      rw [cap.expansion]
      simp only [B,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,basis,mono]
      exact Finset.sum_congr rfl fun m _ => by ring
  · intro s v y
    let b (i g) := ((P i g).eval (C y)).eval s
    let f i := ∑ g, b i g * v^g.val
    refine ⟨pack f,?_,?_,?_⟩
    · exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
        (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le _).trans (Nat.le_of_lt_succ i.isLt))
    · change (pack f).coeff (Fin.last d).val = _
      rw [pack_coeff]
      exact cap.strip hd s v y
    · intro u
      rw [pack_eval]
      simp only [f,b,W,evalBiv,Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun g _ => by ring

#print axioms Caps.toBounds
end
end Harborth.EvenStage.OrderOne

