import EvenScalarHigherDefs

namespace Harborth.EvenStage.General
open Harborth.EvenScalar Harborth.EvenScalar.Grid Harborth.Paper1 Finset
noncomputable section
variable {K : Type} [Field K] {a d L : ℕ}

lemma series_zero (K : Type) [Field K] (m : ℕ) : series K m 0 = 1 := by
  simp [series]

lemma series_succ (K : Type) [Field K] (m w : ℕ) :
    series K (m+1) (w+1) = series K (m+1) w + series K m (w+1) := by
  cases m with
  | zero => simp [series]
  | succ m =>
    simp only [series,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    rw [show m+1+(w+1) = m+1+w+1 by omega,Nat.choose_succ_succ,Nat.cast_add,
      show m+(w+1)=m+1+w by omega]

def polyPart (j k : ℕ) (u v : K) :=
  ∑ w ∈ range (k+1), series K j w * u^(k-w) * v^w

lemma part_zero (j : ℕ) (u v : K) : polyPart j 0 u v = 1 := by
  simp [polyPart,series_zero]

lemma part_succ (j k : ℕ) (u v : K) :
    polyPart j (k+1) u v = u * polyPart j k u v + series K j (k+1) * v^(k+1) := by
  rw [polyPart,sum_range_succ,polyPart,mul_sum,Nat.sub_self,pow_zero,mul_one]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have := mem_range.mp hi
  rw [show k+1-i=k-i+1 by omega,pow_succ]
  ring

lemma part_diag (j k : ℕ) (v : K) :
    polyPart j k v v = series K (j+1) k * v^k := by
  induction k with
  | zero => simp [part_zero,series_zero]
  | succ k ih => rw [part_succ,ih,series_succ]; ring

lemma part_split [CharP K 2] (j k : ℕ) (u v : K) :
    polyPart j (k+1) u v = (u+v) * polyPart (j+1) k u v + polyPart j (k+1) v v := by
  induction k with
  | zero =>
    rw [part_succ,part_succ,part_zero,part_zero,part_zero]
    simp [add_assoc,← add_assoc v,CharTwo.add_self_eq_zero]
  | succ k ih =>
    rw [part_succ j (k+1),ih,part_succ (j+1),part_succ j (k+1),part_diag j (k+1)]
    have two : (2:K) = 0 := by simpa using CharP.cast_eq_zero K 2
    ring_nf
    simp [two]

variable (J : Expansion4 K a d L)
def atomPart (j f : ℕ) (u v : K) :=
  if j ≤ f then polyPart j (f-j) u v else 0

lemma atom_div [CharP K 2] (j f : ℕ) (u v : K) :
    atomPart j f u v = (u+v) * atomPart (j+1) f u v + atomPart j f v v := by
  rcases lt_trichotomy j f with h|h|h
  · simp only [atomPart,if_pos h.le,if_pos (show j+1 ≤ f from h)]
    rw [show f-j=f-(j+1)+1 by omega,part_split j (f-(j+1)) u]
  · subst f; simp [atomPart,part_zero]
  simp only [mul_zero,zero_add,atomPart,if_neg (by omega : ¬j ≤ f),if_neg (by omega : ¬j+1 ≤ f)]

lemma A_atom (j : ℕ) (u s v y : K) :
    A J j u s v y = ∑ t, atomPart j (J.f t) u v *
      EvenScalar.term (J.p t) (J.e t) (J.g t) (J.h t) s v y := by
  rw [A,Fintype.sum_prod_type]
  refine sum_congr rfl fun t _ => ?_
  by_cases z : J.p t = 0
  · simp [Expansion4.weight,EvenScalar.term,z]
  have h := (J.caps t z).1
  unfold caps at h
  by_cases le : j ≤ J.f t
  · rw [atomPart,if_pos le,polyPart,sum_mul,← Fin.sum_univ_eq_sum_range]
    symm
    let e : Fin (J.f t-j+1) → Fin (d+L) := Fin.castLE (by omega)
    apply Fintype.sum_of_injective e (Fin.castLE_injective _)
    · intro w hw
      have bad : ¬ j+w.val ≤ J.f t := fun h => hw ⟨⟨w.val,by omega⟩,rfl⟩
      simp [Expansion4.weight,EvenScalar.term,bad]
    intro w
    have good : j+w.val ≤ J.f t := by omega
    simp only [Expansion4.weight,Expansion4.left,Expansion4.right,e,Fin.val_castLE,
      if_pos good,EvenScalar.term]
    ring
  have bad (w : Fin (d+L)) : ¬ j+w.val ≤ J.f t := by omega
  simp [atomPart,le,Expansion4.weight,EvenScalar.term,bad]

lemma A_div [CharP K 2] (j : ℕ) (u s v y : K) :
    A J j u s v y = (u+v) * A J (j+1) u s v y + A J j v s v y := by
  simp only [A_atom,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [atom_div j _ u]; ring

lemma A_zero (_hd : 0 < d) : A J 0 = J.eval := by
  funext u s v y
  rw [A_atom,Expansion4.eval]
  refine sum_congr rfl fun t _ => ?_
  simp only [atomPart,Nat.zero_le,if_true,Nat.sub_zero,polyPart]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · simp [series_zero]
  intro w _ ne
  simp [series,ne]

#print axioms A_div
#print axioms A_zero
end
end Harborth.EvenStage.General
