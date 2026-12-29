import Even47Convolution
import Even47Moment

/-! Polynomial part at infinity, followed by a free moment. The second
argument q is the power of the other variable v. No value of 1/(u+v)
is evaluated at a node. -/
namespace Harborth.Even47.Compare
open Finset PowerSeries
noncomputable section
variable {k : Type} [Field k] [CharP k 2]

def part (f : ℕ → ℕ → k) : ℕ → ℕ → ℕ → k
  | 0 => f
  | m+1 => paths f m

omit [CharP k 2] in
theorem series_coeff (m b : ℕ) :
    coeff b (invOneSubPow k (m+1)).val = ((m+b).choose b : k) := by
  rw [invOneSubPow_val_succ_eq_mk_add_choose,coeff_mk,Nat.choose_symm_add]

theorem series_inverse (j : ℕ) :
    (invOneSubPow k j).val * (1 + X)^j = (1 : PowerSeries k) := by
  have h : (1 : PowerSeries k) + X = 1 - X := by
    rw [sub_eq_add_neg]
    have e : -(X : PowerSeries k) = X := by
      ext n
      simp only [map_neg,CharTwo.neg_eq]
    rw [e]
  rw [h, ← invOneSubPow_inv_eq_one_sub_pow]
  exact (invOneSubPow k j).val_inv

omit [CharP k 2] in
theorem part_expansion (f : ℕ → ℕ → k) (m n q : ℕ) :
    part f (m+1) n q = ∑ b ∈ range (n-m),
      coeff b (invOneSubPow k (m+1)).val * f (n-(m+1)-b) (q+b) := by
  simp only [part,paths,series_coeff,show n-m-1=n-(m+1) by omega]
  refine sum_congr rfl fun b _ => ?_
  rw [Nat.choose_symm_add (a:=m) (b:=b)]

theorem part_rec (f : ℕ → ℕ → k) (m n q : ℕ) :
    part f (m+1) (n+1) q + part f (m+1) n (q+1) = part f m n q := by
  cases m with
  | zero => simp only [part,at_zero,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  | succ m =>
    simp only [part]
    rw [next,add_comm _ (paths f m n q),add_assoc,CharTwo.add_self_eq_zero,add_zero]

def free {d : ℕ} (u : A d → k) (v : k) (n q : ℕ) :=
  (∑ t, weight u t * u t ^ n) * v^q

theorem threshold {d : ℕ} {u : A d → k} (hu : Function.Injective u)
    (v : k) (n q : ℕ) (h : n+2 ≤ 2*d) : free u v n q = 0 := by
  have hc : Fintype.card (A d) = 2*d := Fintype.card_fin _
  rw [free,power hu n (by omega),if_neg (by omega),zero_mul]

/-- Only powers ≥ 2d−1 contribute, including for the empty truncation. -/
theorem shorten {d : ℕ} {u : A d → k} (hu : Function.Injective u)
    (v : k) (m n q : ℕ) :
    part (free u v) (m+1) n q =
      ∑ b ∈ range (n-m-(2*d-1)), ((m+b).choose b : k) *
        free u v (n-m-1-b) (q+b) := by
  simp only [part,paths]
  simp_rw [Nat.choose_symm_add (a:=m)]
  symm
  refine sum_subset (Finset.range_mono (by omega : n-m-(2*d-1) ≤ n-m)) ?_
  intro b hb h
  simp only [mem_range] at hb h
  rw [threshold hu v _ _ (by omega),mul_zero]

#print axioms series_inverse
#print axioms part_rec
#print axioms shorten
end
end Harborth.Even47.Compare
