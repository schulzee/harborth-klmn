import StripDefs
import CollisionEquivMonomial

/-! Card 120. Encode the hollow matrix from the pencil argument
in four variables using exactly the pencil's monomial order. -/
namespace Harborth.BasePaper.Pencil.Strip
open Harborth.Collision MvPolynomial Finset
noncomputable section
variable {K : Type} [Field K] {l m n a b c : ℕ}

def powers (a b c : ℕ) (i j : Fin (h a b c)) : Collision.Exp :=
  let u := monIdx a b c i
  let v := monIdx a b c j
  quad (r u) (s u) (r v) (s v)

lemma powers_eq (i j p q : Fin (h a b c)) :
    powers a b c i j = powers a b c p q ↔ i = p ∧ j = q := by
  refine ⟨fun e => ?_,by rintro ⟨rfl,rfl⟩; rfl⟩
  exact ⟨(monIdx a b c).injective (Subtype.ext
    (Prod.ext (Fin.ext (congrArg (· 0) e)) (Fin.ext (congrArg (· 1) e)))),
    (monIdx a b c).injective (Subtype.ext
    (Prod.ext (Fin.ext (congrArg (· 2) e)) (Fin.ext (congrArg (· 3) e))))⟩

lemma powers_ok (i j : Fin (h a b c)) :
    let m := powers a b c i j
    allowed a b c (m 0) (m 1) ∧ allowed a b c (m 2) (m 3) := by
  have ok (u : Mon a b c) : allowed a b c (r u) (s u) :=
    ⟨Nat.le_of_lt_succ u.val.1.isLt,Nat.le_of_lt_succ u.val.2.isLt,u.property⟩
  exact ⟨ok (monIdx a b c i),ok (monIdx a b c j)⟩

lemma exists_powers {m : Collision.Exp} (u : allowed a b c (m 0) (m 1))
    (v : allowed a b c (m 2) (m 3)) :
    ∃ i j, powers a b c i j = m := by
  let p : Mon a b c := ⟨(⟨m 0,Nat.lt_succ_of_le u.1⟩,⟨m 1,Nat.lt_succ_of_le u.2.1⟩),u.2.2⟩
  let q : Mon a b c := ⟨(⟨m 2,Nat.lt_succ_of_le v.1⟩,⟨m 3,Nat.lt_succ_of_le v.2.1⟩),v.2.2⟩
  refine ⟨(monIdx a b c).symm p,(monIdx a b c).symm q,?_⟩
  simp only [powers,Equiv.apply_symm_apply]
  exact quad_eta _

def encodeP (a b c : ℕ) (f : AltIndex (h a b c) → K) : Collision.Poly K :=
  ∑ i, ∑ j, monomial (powers a b c i j) (hollow K _ f i j)

lemma encodeP_coeff (f : AltIndex (h a b c) → K) (i j : Fin (h a b c)) :
    coeff (powers a b c i j) (encodeP a b c f) = hollow K _ f i j := by
  rw [encodeP,coeff_sum,sum_eq_single_of_mem i (mem_univ _)]
  · rw [coeff_sum,sum_eq_single_of_mem j (mem_univ _),coeff_monomial,if_pos rfl]
    intro q _ ne
    rw [coeff_monomial,if_neg (fun e => ne ((powers_eq _ _ _ _).mp e).2)]
  intro p _ ne
  rw [coeff_sum]
  exact sum_eq_zero fun q _ => by
    rw [coeff_monomial,if_neg (fun e => ne ((powers_eq _ _ _ _).mp e).1)]

lemma encodeP_support (f : AltIndex (h a b c) → K) :
    Support a b c (encodeP a b c f) := by
  intro m ne
  by_contra bad
  apply ne
  rw [encodeP,coeff_sum]
  refine sum_eq_zero fun i _ => ?_
  rw [coeff_sum]
  refine sum_eq_zero fun j _ => ?_
  rw [coeff_monomial,if_neg (fun e : powers a b c i j = m => bad (e ▸ powers_ok i j))]

lemma encodeP_value (L : Nodes K l m n) (f : AltIndex (h a b c) → K) (e d) :
    value (encodeP a b c f) (point L e) (point L d) = atPair L a b c f e d := by
  simp only [value,encodeP,map_sum,atPair,pairing]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [eval_monomial,exp_prod]
  let u := monIdx a b c i
  let v := monIdx a b c j
  change hollow K _ f i j * ((point L e).1^r u*((point L e).2^s u*
    ((point L d).1^r v*(point L d).2^s v))) = _
  simp only [row,ev,mul_assoc,u,v]

#print axioms encodeP_coeff
#print axioms encodeP_value
end
end Harborth.BasePaper.Pencil.Strip
