import TenDiscColumns

namespace Harborth.EvenStage.Ten.Discrepancy
open Harborth.Paper1 Harborth.EvenScalar Finset Polynomial
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {D : Data K 9 10} {M : Terms K}
    {V : K → K → K → K}

omit [CharP K 2] in
private lemma total_add (V W : K → K → K → K) :
    total D M (fun s v y => V s v y + W s v y) = total D M V + total D M W := by
  simp [total,block,mul_add,sum_add_distrib]

theorem difference
    (scaled : ∀ a b : ℕ, b ≤ 3 → total D M (fun s v y => V s v y * ((s+y)*s^a*y^b)) = 0)
    (k l : ℕ) (hk : k ≤ 4) (hl : l ≤ 4) :
    total D M (fun s v y => V s v y * (s^k*y^l+s^l*y^k)) = 0 := by
  let L (a b : ℕ) := fun s v y => V s v y * (s^a*y^b)
  let Z (a b) := total D M (L a b)
  have step (a b : ℕ) (hb : b ≤ 3) : Z (a+1) b = Z a (b+1) := by
    have h := scaled a b hb
    have f : (fun s v y => V s v y * ((s+y)*s^a*y^b)) =
        (fun s v y => L (a+1) b s v y + L a (b+1) s v y) := by
      funext s v y
      unfold L
      ring
    rw [f,total_add] at h
    exact sub_eq_zero.mp (by rw [CharTwo.sub_eq_add]; exact h)
  have move (a b n : ℕ) (hb : b+n ≤ 4) : Z (a+n) b = Z a (b+n) := by
    induction n generalizing b with
    | zero => rfl
    | succ n ih =>
      rw [← Nat.add_assoc,step _ _ (by omega),ih (b+1) (by omega)]
      congr 1
      omega
  have sym : Z k l = Z l k := by
    rcases le_total k l with h|h
    · simpa only [Nat.add_sub_of_le h] using (move k k (l-k) (by omega)).symm
    · simpa only [Nat.add_sub_of_le h] using move l l (k-l) (by omega)
  simp_rw [mul_add]
  rw [total_add]
  change Z k l + Z l k = 0
  rw [sym,CharTwo.add_self_eq_zero]

omit [CharP K 2] in
lemma pair_box (k l : ℕ) (hk : k ≤ 4) (hl : l ≤ 4) :
    Box 4 0 4 (fun s _ y : K => s^k*y^l+s^l*y^k) := by
  have term (a b : ℕ) (ha : a ≤ 4) (hb : b ≤ 4) :
      Box 4 0 4 (fun s _ y : K => s^a*y^b) := by
    simpa only [pow_zero,mul_one,one_mul] using
      (Box.powers (K:=K) a 0 b).mul (Box.konst 1)
        (g:=4) (h:=0) (i:=4) (by omega) le_rfl (by omega)
  exact (term k l hk hl).add (term l k hl hk)

#print axioms difference
end
end Harborth.EvenStage.Ten.Discrepancy
