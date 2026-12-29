import OrderFreeAxis
/-! A canonical B1 pairing for the balanced signed-axis relation.
The choice of gap on each of the two base stars is that of Lemma 7. -/
namespace Harborth.OrderFree
open Finset
noncomputable section
variable {K : Type} [Field K] {N M : ℕ} (A : Axis N) (P : Axis M)

def corner (A : Axis N) := A.base ∈ A.side ∧ ∀ i ∈ A.side, i ≤ A.base

def incident (K : Type) [Field K] : Arr K N M := fun e f =>
  (if e.1 = f.1 then 1 + A.sideBit K e.1 else 0) +
  (if e.2 = f.2 then P.sideBit K e.2 else 0)

def ribbon (K : Type) [Field K] : Arr K N M :=
  mask A P K + rev (mask A P K) + residue A P K + incident A P K

def basePaths (R : Arr K N M) : Arr K N M := fun e f =>
  R (A.base,e.2) f + R (A.base,P.base) f + R (e.1,P.base) f

theorem far_bit (c : corner A) (i) : A.bit K A.base i = 0 := by
  have h : ¬ A.near A.base i := fun h => (c.2 _ (h.1.mp c.1)).not_gt h.2
  simp [Axis.bit,h]

variable [CharP K 2]

theorem to_far (c : corner A) (i) : A.bit K i A.base = A.sideBit K i + A.atBase K i := by
  obtain ⟨h,b⟩ := c
  by_cases e : i = A.base
  · subst i
    simp [Axis.bit,Axis.near,Axis.sideBit,Axis.atBase,h,CharTwo.add_self_eq_zero]
  by_cases t : i ∈ A.side
  · simp [Axis.bit,Axis.near,Axis.same,Axis.sideBit,Axis.atBase,e,t,h,lt_of_le_of_ne (b i t) e]
  simp [Axis.bit,Axis.near,Axis.same,Axis.sideBit,Axis.atBase,e,t,h]

theorem base_source (c : corner A) (j : Fin N) (p q : Fin M) (ne : p ≠ q) :
    ribbon A P K (A.base,p) (j,q) = A.sideBit K j * P.bit K p q + A.atBase K j * P.sideBit K p := by
  have a : A.sideBit K A.base = 1 := if_pos c.1
  simp only [ribbon,rev,mask,residue,incident,tensor,Pi.add_apply,far_bit A c,to_far A c,a,
    CharTwo.add_self_eq_zero,ite_self,if_neg ne]
  have t := side_bit_eq (K:=K) P p q ne
  have z (v : K) : 2*v = 0 := by rw [two_mul,CharTwo.add_self_eq_zero]
  linear_combination t + z (1 + P.sideBit K q + P.sideBit K p + A.sideBit K j * P.sideBit K p)

theorem base_target (c : corner P) (q : Fin M) (i j : Fin N) (ne : i ≠ j) :
    ribbon A P K (i,P.base) (j,q) = A.bit K i j * P.sideBit K q + (1+A.sideBit K i)*P.atBase K q := by
  have a : P.sideBit K P.base = 1 := if_pos c.1
  have b : (if P.base = q then (1 : K) else 0) = P.atBase K q := by simp [Axis.atBase,eq_comm]
  simp only [ribbon,rev,mask,residue,incident,tensor,Pi.add_apply,far_bit P c,to_far P c,a,
    if_neg ne,b]
  have t := side_bit_eq (K:=K) A i j ne
  have z (v : K) : 2*v = 0 := by rw [two_mul,CharTwo.add_self_eq_zero]
  linear_combination t + z (1 + A.sideBit K i + A.sideBit K j + A.sideBit K i * P.sideBit K q)

theorem diagonal (i : Fin N) (p : Fin M) : ribbon A P K (i,p) (i,p) = 1 := by
  have i0 : A.bit K i i = 0 := by simp [Axis.bit,Axis.near]
  have p0 : P.bit K p p = 0 := by simp [Axis.bit,Axis.near]
  simp only [ribbon,rev,mask,residue,incident,tensor,Pi.add_apply,i0,p0,if_true]
  have z (v : K) : 2*v = 0 := by rw [two_mul,CharTwo.add_self_eq_zero]
  linear_combination z (A.sideBit K i + P.sideBit K p + A.sideBit K i * P.sideBit K p)

theorem independent (i j : Fin N) (p q : Fin M) (hi : i ≠ j) (hp : p ≠ q) :
    ribbon A P K (i,p) (j,q) = if Cross A P (i,p) (j,q) then 1 else 0 := by
  have ca : A.bit K j i = 1 + A.sideBit K i + A.sideBit K j - A.bit K i j :=
    eq_sub_of_add_eq' (side_bit_eq A i j hi)
  have cp : P.bit K q p = 1 + P.sideBit K p + P.sideBit K q - P.bit K p q :=
    eq_sub_of_add_eq' (side_bit_eq P p q hp)
  trans A.bit K i j * P.bit K q p + A.bit K j i * P.bit K p q
  · simp only [ribbon,rev,mask,residue,incident,tensor,Pi.add_apply,ca,cp,if_neg hi,if_neg hp]
    have z (x : K) : 2 * x = 0 := by rw [two_mul,CharTwo.add_self_eq_zero]
    linear_combination z (A.sideBit K i * P.sideBit K p + A.sideBit K i +
      A.sideBit K i * P.sideBit K q + P.sideBit K p + A.sideBit K j * P.sideBit K p +
      A.bit K i j * P.bit K p q - A.bit K i j * P.sideBit K p - A.sideBit K i * P.bit K p q)
  · by_cases h : A.near i j
    · have h' : ¬ A.near j i := fun a => h.2.not_gt a.2
      simp [Cross,Axis.bit,h,h']
    by_cases h' : A.near j i <;> simp [Cross,Axis.bit,h,h']

theorem paths (ca : corner A) (cp : corner P) (i j : Fin N) (p q : Fin M)
    (hi : i ≠ j) (hp : p ≠ q) :
    basePaths A P (ribbon A P K) (i,p) (j,q) = pathMask A P K (i,p) (j,q) := by
  have a : A.sideBit K A.base = 1 := if_pos ca.1
  have b : P.sideBit K P.base = 1 := if_pos cp.1
  have o : ribbon A P K (A.base,P.base) (j,q) = A.atBase K j := by
    by_cases h : P.base = q
    · subst q
      by_cases e : A.base = j
      · subst j; simp [diagonal,Axis.atBase]
      rw [base_target A P cp _ _ _ e,far_bit A ca,a,CharTwo.add_self_eq_zero]
      simp [Axis.atBase,Ne.symm e]
    rw [base_source A P ca _ _ _ h,far_bit P cp,b,mul_one,mul_zero,zero_add]
  simp only [basePaths,base_source A P ca j p q hp,base_target A P cp q i j hi,o,
    pathMask,mask,Pi.add_apply,tensor]
  ring

theorem same_column (i : Fin N) (p q : Fin M) (ne : p ≠ q) :
    ribbon A P K (i,p) (i,q) = P.bit K p q + P.sideBit K p + 1 + A.sideBit K i := by
  have i0 : A.bit K i i = 0 := by simp [Axis.bit,Axis.near]
  have cp : P.bit K q p = 1 + P.sideBit K p + P.sideBit K q - P.bit K p q :=
    eq_sub_of_add_eq' (side_bit_eq P p q ne)
  simp only [ribbon,rev,mask,residue,incident,tensor,Pi.add_apply,i0,cp,if_true,if_neg ne]
  have z (v : K) : 2*v = 0 := by rw [two_mul,CharTwo.add_self_eq_zero]
  linear_combination z (A.sideBit K i + A.sideBit K i * P.sideBit K p + A.sideBit K i * P.sideBit K q)

theorem same_row (i j : Fin N) (p : Fin M) (ne : i ≠ j) :
    ribbon A P K (i,p) (j,p) = A.bit K i j + A.sideBit K i + P.sideBit K p := by
  have p0 : P.bit K p p = 0 := by simp [Axis.bit,Axis.near]
  have ca : A.bit K j i = 1 + A.sideBit K i + A.sideBit K j - A.bit K i j :=
    eq_sub_of_add_eq' (side_bit_eq A i j ne)
  simp only [ribbon,rev,mask,residue,incident,tensor,Pi.add_apply,p0,ca,if_true,if_neg ne]
  have z (v : K) : 2*v = 0 := by rw [two_mul,CharTwo.add_self_eq_zero]
  linear_combination z (P.sideBit K p + A.sideBit K i * P.sideBit K p + A.sideBit K j * P.sideBit K p)

theorem incident_sum (i j : Fin N) (p q : Fin M) (hi : i = j ∧ p ≠ q ∨ i ≠ j ∧ p = q) :
    ribbon A P K (i,p) (j,q) + ribbon A P K (j,q) (i,p) = 1 := by
  have z (v : K) : 2*v = 0 := by rw [two_mul,CharTwo.add_self_eq_zero]
  rcases hi with ⟨rfl,h⟩|⟨h,rfl⟩
  · rw [same_column A P i p q h,same_column A P i q p h.symm]
    linear_combination side_bit_eq (K:=K) P p q h +
      z (P.sideBit K p + P.sideBit K q + 1 + A.sideBit K i)
  · rw [same_row A P i j p h,same_row A P j i p h.symm]
    linear_combination side_bit_eq (K:=K) A i j h +
      z (A.sideBit K i + A.sideBit K j + P.sideBit K p)

#print axioms independent
#print axioms incident_sum
#print axioms diagonal
#print axioms paths
end
end Harborth.OrderFree
