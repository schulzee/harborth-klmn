import PencilWeights

namespace Harborth.BasePaper.Pencil
open Harborth.Upper Harborth.Ribbon
noncomputable section
variable {K : Type} [Field K] {l m n a b c A B C : ℕ} (L : Nodes K l m n)

abbrev Mon (a b c : ℕ) :=
  {p : Fin (b+c+1) × Fin (a+c+1) // c ≤ p.1.val + p.2.val ∧ p.1.val + p.2.val ≤ a+b+c}
abbrev r (u : Mon a b c) := u.val.1.val
abbrev s (u : Mon a b c) := u.val.2.val

def point : Edge l m n → K × K
  | .inl (i,j) => (L.t j,L.s i)
  | .inr (.inl (j,k)) => (L.t j,L.w k * L.t j)
  | .inr (.inr (k,i)) => (L.s i / L.w k,L.s i)
def ev (u : Mon a b c) (e : Edge l m n) := (point L e).1 ^ r u * (point L e).2 ^ s u

def starA (i : Fin l) : Fin m ⊕ Fin n → Edge l m n :=
  Sum.elim (fun j => .inl (i,j)) (fun k => .inr (.inr (k,i)))
def starB (j : Fin m) : Fin l ⊕ Fin n → Edge l m n :=
  Sum.elim (fun i => .inl (i,j)) (fun k => .inr (.inl (j,k)))
def starC (k : Fin n) : Fin l ⊕ Fin m → Edge l m n :=
  Sum.elim (fun i => .inr (.inr (k,i))) (fun j => .inr (.inl (j,k)))

lemma wtA (i : Fin l) (p) : μ L (starA i p) = (dA L i)⁻¹ * (den (nodeA L i) p)⁻¹ := by
  cases p <;> simp [μ,starA,edgeDen,mul_inv_rev,mul_comm]
lemma wtB (j : Fin m) (p) : μ L (starB j p) = (dB L j)⁻¹ * (den (nodeB L j) p)⁻¹ := by
  cases p
  · rw [μ,starB,Sum.elim_inl,AB]; simp [mul_comm]
  · simp [μ,starB,edgeDen,mul_inv_rev,mul_comm]
lemma wtC (k : Fin n) (p) : μ L (starC k p) * nodeC L k p ^ (n-1) =
    (dC L k)⁻¹ * (den (nodeC L k) p)⁻¹ := by
  have h : nodeC L k p ≠ 0 := by
    cases p with
    | inl i => exact div_ne_zero (L.ns i) (L.nw k)
    | inr j => exact L.nt j
  have eq : edgeDen L (starC k p) = dC L k * den (nodeC L k) p * nodeC L k p ^ (n-1) := by
    cases p
    · exact CA _ _ _
    · exact BC _ _ _
  rw [μ,eq,mul_inv, mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ h),mul_one,mul_inv]

lemma atA (u : Mon a b c) (i : Fin l) (p) :
    ev L u (starA i p) = L.s i ^ s u * nodeA L i p ^ r u := by
  cases p <;> exact mul_comm _ _
lemma atB (u : Mon a b c) (j : Fin m) (p) :
    ev L u (starB j p) = L.t j ^ r u * nodeB L j p ^ s u := by cases p <;> rfl
lemma atC (u : Mon a b c) (k : Fin n) (p) :
    ev L u (starC k p) = L.w k ^ s u * nodeC L k p ^ (r u+s u) := by
  have e : point L (starC k p) = (nodeC L k p, L.w k * nodeC L k p) := by
    cases p
    · simp [point,starC,nodeC,mul_div_cancel₀ _ (L.nw k)]
    · rfl
  rw [ev,e]; simp only [mul_pow,pow_add]; ring

lemma cycle_of_stars (z : Edge l m n → K)
    (ha : ∀ i, ∑ p, z (starA i p) = 0)
    (hb : ∀ j, ∑ p, z (starB j p) = 0)
    (hc : ∀ k, ∑ p, z (starC k p) = 0) :
    cycle PL.first PL.lastV z := by
  have aux {u v : ℕ} (f : Fin u → Fin v → K) (i : Fin u) :
      (∑ j, ∑ k, if j = i then f j k else 0) = ∑ k, f i k := by
    rw [Finset.sum_comm]; simp
  intro v
  rcases v with i | (j|k)
  · simpa [Fintype.sum_sum_type,Fintype.sum_prod_type,PL.first,PL.lastV,ends,starA,aux]
      using ha i
  · simpa [Fintype.sum_sum_type,Fintype.sum_prod_type,PL.first,PL.lastV,ends,starB,aux,add_comm]
      using hb j
  · simpa [Fintype.sum_sum_type,Fintype.sum_prod_type,PL.first,PL.lastV,ends,starC,aux]
      using hc k

variable [CharP K 2]
lemma product_cycle (hl : a+A+1=l) (hm : b+B+1=m) (hn : c+C+1=n)
    (u : Mon a b c) (v : Mon A B C) :
    cycle PL.first PL.lastV (fun e => μ L e * ev L u e * ev L v e) := by
  apply cycle_of_stars
  · intro i
    have h := moment _ (injA L i) (r u+r v)
      (by simp [r]; omega)
    rw [← mul_zero ((dA L i)⁻¹ * L.s i ^ s u * L.s i ^ s v),← h,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [wtA,atA,atA,pow_add]; ring
  · intro j
    have h := moment _ (injB L j) (s u+s v)
      (by simp [s]; omega)
    rw [← mul_zero ((dB L j)⁻¹ * L.t j ^ r u * L.t j ^ r v),← h,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [wtB,atB,atB,pow_add]; ring
  · intro k
    let d := r u+s u+(r v+s v)-(n-1)
    have pu : c ≤ r u+s u ∧ r u+s u ≤ a+b+c := u.property
    have pv : C ≤ r v+s v ∧ r v+s v ≤ A+B+C := v.property
    have h := moment _ (injC L k) d (by simp [d]; omega)
    rw [← mul_zero ((dC L k)⁻¹ * L.w k ^ s u * L.w k ^ s v),← h,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [atC,atC]
    have exp : nodeC L k p ^ (r u+s u) * nodeC L k p ^ (r v+s v) =
        nodeC L k p ^ (n-1) * nodeC L k p ^ d := by
      rw [← pow_add, ← pow_add,show r u+s u+(r v+s v)= n-1+d by unfold d; omega]
    calc
      _ = μ L (starC k p) * (nodeC L k p ^ (r u+s u) * nodeC L k p ^ (r v+s v)) *
          L.w k ^ s u * L.w k ^ s v := by ring
      _ = _ := by rw [exp,← mul_assoc,wtC]; ring

theorem tensor_balance (hl : a+A+1=l) (hm : b+B+1=m) (hn : c+C+1=n)
    (D : PL l m n) (F : Mon a b c × Mon a b c → K) (Z : Mon A B C × Mon A B C → K) :
    ∑ e, ∑ d, μ L e * μ L d * tensorEval (ev L) F e d *
      tensorEval (ev L) Z d e * D.matrix K e d = 0 :=
  D.matrix_tensor (ev L) (ev L) (μ L) (product_cycle L hl hm hn) F Z

#print axioms product_cycle
#print axioms tensor_balance
end
end Harborth.BasePaper.Pencil
