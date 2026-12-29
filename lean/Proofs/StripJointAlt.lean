import StripJointEncode
namespace Harborth.BasePaper.Pencil.Strip
open Harborth.Collision MvPolynomial Finset
noncomputable section
variable {K : Type} [Field K] {l m n a b c : ℕ}

def upperEntry {d : ℕ} (f : AltIndex d → K) (i j : Fin d) :=
  if u : i.val < j.val then f ⟨j,⟨i.val,u⟩⟩ else 0

lemma encodeP_alt [CharP K 2] (f : AltIndex (h a b c) → K) :
    Alternating (encodeP a b c f) := by
  constructor
  · simp only [encodeP,map_sum,swap_monomial]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [hollow_symm]
    rfl
  have u (i j : Fin (h a b c)) : hollow K _ f i j = upperEntry f i j + upperEntry f j i := rfl
  have e (i j : Fin (h a b c)) :
      foldExp (powers a b c i j) = foldExp (powers a b c j i) := by
    simp only [foldExp,powers,quad0,quad1,quad2,quad3]
    rw [add_comm (r _),add_comm (s _)]
  simp only [encodeP,map_sum,fold_monomial,u,map_add,sum_add_distrib]
  apply add_eq_zero_iff_eq_neg.mpr
  rw [CharTwo.neg_eq,sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [e]

def decodeP (a b c : ℕ) (J : Collision.Poly K) (t : AltIndex (h a b c)) :=
  coeff (powers a b c ⟨t.2.val,lt_trans t.2.isLt t.1.isLt⟩ t.1) J

lemma upper_value {d : ℕ} (f : AltIndex d → K) (i j : Fin d) (ij : i.val < j.val) :
    hollow K _ f i j = f ⟨j,⟨i.val,ij⟩⟩ := by
  change upperEntry f i j + upperEntry f j i = _
  rw [upperEntry,upperEntry,dif_pos ij,dif_neg (not_lt.mpr ij.le),add_zero]

lemma decode_encode (f : AltIndex (h a b c) → K) :
    decodeP a b c (encodeP a b c f) = f := by
  funext t
  rw [decodeP,encodeP_coeff,upper_value _ _ _ t.2.isLt]

lemma encode_decode [CharP K 2] {J : Collision.Poly K} (sup : Support a b c J) (alt : Alternating J) :
    encodeP a b c (decodeP a b c J) = J := by
  let P := encodeP a b c (decodeP a b c J)
  have ps : Support a b c P := encodeP_support _
  have top (i j : Fin (h a b c)) (lt : i.val < j.val) :
      coeff (powers a b c i j) P = coeff (powers a b c i j) J := by
    unfold P
    rw [encodeP_coeff,upper_value _ _ _ lt]
    rfl
  apply sub_eq_zero.mp
  apply diag_support_zero
  · intro m hm
    have nz : coeff m P - coeff m J ≠ 0 := by rw [← coeff_sub]; exact mem_support_iff.mp hm
    have ok : allowed a b c (m 0) (m 1) ∧ allowed a b c (m 2) (m 3) := by
      by_cases hP : coeff m P = 0
      · exact sup m fun eq => nz (by rw [hP,eq,sub_zero])
      exact ps m hP
    obtain ⟨i,j,rfl⟩ := exists_powers ok.1 ok.2
    rcases lt_trichotomy i.val j.val with ij|ij|ij
    · exact (nz (sub_eq_zero.mpr (top i j ij))).elim
    · obtain rfl := Fin.ext ij
      exact ⟨rfl,rfl⟩
    · apply False.elim
      apply nz
      rw [sub_eq_zero]
      change coeff (reverseExp (powers a b c j i)) P = coeff (reverseExp (powers a b c j i)) J
      have hp : swapSlots P = P := (encodeP_alt _).1
      rw [← hp,← alt.1,swap_coeff,swap_coeff]
      exact top j i ij
  · rw [map_sub,(encodeP_alt _).2,alt.2,sub_zero]

#print axioms decode_encode
#print axioms encode_decode
end
end Harborth.BasePaper.Pencil.Strip
