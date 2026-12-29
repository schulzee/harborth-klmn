import SevenDivideDetector
import EvenStageKeys

/-! The high column coefficient of a seven-row atom has opposite row
power zero. Common-row specialization is therefore injective there. -/
namespace Harborth.BasePaper.Spoke.Seven
open Harborth.EvenStage Harborth.ParallelSmallOdd Finset
noncomputable section
variable {K : Type} [Field K] {d n : ℕ}
set_option maxHeartbeats 1400000

private lemma pick {ι : Type} [Fintype ι] {x : Fin n → K} (hx : Function.Injective x)
    (f : ι → ℕ) (hf : ∀ t, f t < n) (a : ι → K)
    (z : ∀ i, ∑ t, a t * x i ^ f t = 0) (r : ℕ) (hr : r < n) :
    ∑ t, (if f t = r then a t else 0) = 0 := by
  let c (j : Fin n) := ∑ t, if f t = j.val then a t else 0
  have e (i) : series c (x i) = 0 := by
    rw [← z i]
    simp only [series,smul_eq_mul,c,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_eq_single_of_mem (⟨f t,hf t⟩ : Fin n) (mem_univ _)]
    · simp [mul_comm]
    · intro j _ h
      have ne : f t ≠ j.val := fun e => h (Fin.ext e.symm)
      simp [ne]
  exact series_inj hx le_rfl e ⟨r,hr⟩

private lemma top_shape (t : Atom 3 d 2) :
    t.val.1.1.val < d ∧ t.val.2.1.val ≤ d ∧
    (t.val.2.1.val = d → t.val.1.2.val = 0) := by
  have h := t.property
  dsimp only [orig,caps] at h
  omega

private lemma top_joint (E : Data K 7 (2*d)) (hd : 3 ≤ d) (C : Coeff K 3 d 2)
    (z : ∀ i u v, eval C u (E.x i) v (E.x i) = 0) (i : Fin 7) (u : K) :
    ∑ t : Atom 3 d 2, (if t.val.2.1.val = d then C t else 0) * E.x i ^ t.val.2.2.val *
      u ^ t.val.1.1.val = 0 := by
  let a (t : Atom 3 d 2) := C t * u ^ t.val.1.1.val * E.x i ^ t.val.1.2.val * E.x i ^ t.val.2.2.val
  let b (t : Atom 3 d 2) := -(C t * u ^ t.val.2.1.val * E.x i ^ t.val.2.2.val * E.x i ^ t.val.1.2.val)
  let f (t : Atom 3 d 2) := t.val.2.1.val
  let g (t : Atom 3 d 2) := t.val.1.1.val
  have e (j) : (∑ t, Sum.elim a b t * E.u j ^ Sum.elim f g t) = 0 := by
    unfold eval at z
    rw [← z i u (E.u j),Fintype.sum_sum_type,← sum_add_distrib]
    exact sum_congr rfl fun t _ => by simp only [Sum.elim_inl,Sum.elim_inr,a,b,f,g,alt,term]; ring
  have small (t) : Sum.elim f g t < 2*d := by
    cases t with
    | inl t => exact lt_of_le_of_lt (top_shape t).2.1 (by omega)
    | inr t => exact lt_trans (top_shape t).1 (by omega)
  have h := pick E.hu _ small _ e d (by omega)
  rw [Fintype.sum_sum_type,← sum_add_distrib] at h
  refine Eq.trans ?_ h
  refine sum_congr rfl fun t _ => ?_
  rw [if_neg (show Sum.elim f g (.inr t) ≠ d from (top_shape t).1.ne),add_zero]
  by_cases he : t.val.2.1.val = d
  · rw [if_pos he,if_pos (show Sum.elim f g (.inl t) = d from he)]
    simp only [Sum.elim_inl,a,(top_shape t).2.2 he,pow_zero]
    ring
  · rw [if_neg he,if_neg (show Sum.elim f g (.inl t) ≠ d from he),zero_mul,zero_mul]

theorem first_cap (E : Data K 7 (2*d)) (hd : 3 ≤ d) (C : Coeff K 3 d 2)
    (z : ∀ i u v, eval C u (E.x i) v (E.x i) = 0) :
    ∀ a, C a ≠ 0 → a.val.1.1.val < d ∧ a.val.2.1.val < d := by
  intro a ne
  refine ⟨(top_shape a).1,?_⟩
  by_contra! h
  have ag : a.val.2.1.val = d := le_antisymm (top_shape a).2.1 h
  let A (t : Atom 3 d 2) := if t.val.2.1.val = d then C t else 0
  let B (t : Atom 3 d 2) := if t.val.1.1.val = a.val.1.1.val then A t else 0
  have e (i : Fin 7) : ∑ t : Atom 3 d 2, B t * E.x i ^ t.val.2.2.val = 0 := by
    have g := pick E.hu (fun t : Atom 3 d 2 => t.val.1.1.val)
      (fun t => lt_trans (top_shape t).1 (by omega)) (fun t => A t * E.x i ^ t.val.2.2.val)
      (fun j => top_joint E hd C z i (E.u j)) a.val.1.1.val (lt_trans (top_shape a).1 (by omega))
    simpa only [B,ite_mul,zero_mul] using g
  have b := pick E.hx (fun t : Atom 3 d 2 => t.val.2.2.val) (fun t => by omega)
    B e a.val.2.2.val (by omega)
  rw [sum_eq_single_of_mem a (mem_univ _)] at b
  · exact ne (by simpa [A,B,ag] using b)
  · intro t _ ht
    by_cases hy : t.val.2.2.val = a.val.2.2.val
    · by_cases hu : t.val.1.1.val = a.val.1.1.val
      · by_cases hv : t.val.2.1.val = d
        · exfalso
          apply ht
          apply Subtype.ext
          exact Prod.ext (Prod.ext (Fin.ext hu)
            (Fin.ext (((top_shape t).2.2 hv).trans ((top_shape a).2.2 ag).symm)))
            (Prod.ext (Fin.ext (hv.trans ag.symm)) (Fin.ext hy))
        · simp [A,B,hv]
      · simp [B,hu]
    · simp [hy]

#print axioms first_cap
end
end Harborth.BasePaper.Spoke.Seven
