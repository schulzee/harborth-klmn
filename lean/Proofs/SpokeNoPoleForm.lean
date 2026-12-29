import SpokeGridCore
import SpokeNoPoleLeading
import ResidueDoubleBasics

/-! Polynomial highest-order coefficient, including its two degree caps. -/
namespace Harborth.BasePaper.Spoke.Highest
open Harborth.ParallelSmallOdd Harborth.ResidueDouble Finset Coupled NoPole Polynomial
noncomputable section
variable {K : Type} [Field K] {a d h L : ℕ}

def reduced (q : Index a d h) (L : ℕ) (x y : K) :=
  x ^ (min q.j d - (q.k-h)) * y ^ (q.j-d) * (x+y)^(q.k-h-(L+1))

def form (A : MatrixU K a d h) (L : ℕ) (r x y : K) :=
  ∑ p, ∑ q, if p.k+L=h then A p q * r^p.j * reduced q L x y else 0

lemma restore (q : Index a d h) (high : h+L+1 ≤ q.k) (x y : K) :
    reduced q L x y * (x+y)^(L+1) = pol q x y := by
  rw [reduced,mul_assoc,← pow_add,Nat.sub_add_cancel (by omega),pol]

lemma degx (q : Index a d h) (high : h+L+1 ≤ q.k) (y : K) :
    Deg (d-1-L) (fun x => reduced q L x y) := by
  refine ⟨X ^ (min q.j d - (q.k-h)) * C (y ^ (q.j-d)) * (X+C y)^(q.k-h-(L+1)),
    natDegree_mul_le.trans ?_,by simp [reduced]⟩
  apply le_trans (Nat.add_le_add_right (natDegree_mul_C_le _ _) _)
  rw [natDegree_X_pow,natDegree_pow,natDegree_X_add_C]
  have := q.hk
  omega

lemma degy (q : Index a d h) (high : h+L+1 ≤ q.k) (x : K) :
    Deg (a-1-L) (fun y => reduced q L x y) := by
  refine ⟨C (x ^ (min q.j d - (q.k-h))) * X ^ (q.j-d) * (X+C x)^(q.k-h-(L+1)),
    natDegree_mul_le.trans ?_,by simp [reduced,add_comm]⟩
  apply le_trans (Nat.add_le_add_right (natDegree_C_mul_le _ _) _)
  rw [natDegree_X_pow,natDegree_pow,natDegree_X_add_C]
  have := q.hk
  omega

variable (A : MatrixU K a d h)
lemma degree_r (L : ℕ) (x y : K) : Deg (a+d) (fun r => form A L r x y) := by
  apply Deg.sum; intro p; apply Deg.sum; intro q
  by_cases hp : p.k+L=h
  · refine ⟨C (A p q * reduced q L x y) * X ^ p.j,?_,?_⟩
    · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow]; exact p.hj)
    · intro r; simp only [hp,if_true,eval_mul,eval_C,eval_pow,eval_X]; ring
  · exact ⟨0,by simp,by simp [hp]⟩

variable (strict : ∀ p q, A p q ≠ 0 → 2*h < p.k+q.k)
include strict

lemma degree_x (L : ℕ) (r y : K) : Deg (d-1-L) (fun x => form A L r x y) := by
  apply Deg.sum; intro p; apply Deg.sum; intro q
  by_cases hp : p.k+L=h
  · by_cases e : A p q = 0
    · exact ⟨0,by simp,by simp [e]⟩
    simp only [hp,if_true]
    exact (degx q (L:=L) (by have := strict p q e; omega) y).scale _
  · exact ⟨0,by simp,by simp [hp]⟩

lemma degree_y (L : ℕ) (r x : K) : Deg (a-1-L) (fun y => form A L r x y) := by
  apply Deg.sum; intro p; apply Deg.sum; intro q
  by_cases hp : p.k+L=h
  · by_cases e : A p q = 0
    · exact ⟨0,by simp,by simp [e]⟩
    simp only [hp,if_true]
    exact (degy q (L:=L) (by have := strict p q e; omega) x).scale _
  · exact ⟨0,by simp,by simp [hp]⟩

lemma form_eq (L : ℕ) (r x y : K) (nx : x ≠ 0) (ny : x+y ≠ 0) :
    form A L r x y = highest A L r x y := by
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  by_cases e : A p q = 0
  · simp [e]
  split
  · next hp =>
    have high : h+L+1 ≤ q.k := by have := strict p q e; omega
    rw [← pol_gg q (by omega) nx ny,← restore q high,mul_div_cancel_right₀ _ (pow_ne_zero _ ny)]
  · rfl

theorem nonzero [Infinite K] (high : Highest A L) :
    ∃ r x y : K, form A L r x y ≠ 0 := by
  by_contra! z
  obtain ⟨p,q,ne,e⟩ := high.witness
  have row (x y : K) : ∑ i, A p i * reduced i L x y = 0 := by
    refine GridCore.independent (fun i : Index a d h => i.k+L=h)
      (fun i => ∑ j, A i j * reduced j L x y) Index.j ?_ ?_ p e
    · intro i j hi hj hij
      exact Index.ext hij (by omega)
    · intro r
      refine Eq.trans ?_ (z r x y)
      refine sum_congr rfl fun i _ => ?_
      split
      · next hi =>
        rw [sum_mul]
        exact sum_congr rfl fun _ _ => by ring
      · next hi => simp
  have t : A p = 0 := by
    apply pol_independent
    · intro j nz
      have := strict p j nz
      omega
    intro x y
    have eq := congrArg (fun c => c * (x+y)^(L+1)) (row x y)
    simp only [sum_mul,zero_mul] at eq
    refine Eq.trans ?_ eq
    refine sum_congr rfl fun j _ => ?_
    by_cases nz : A p j = 0
    · simp [nz]
    have v : h+L+1 ≤ j.k := by have := strict p j nz; omega
    rw [mul_assoc,restore j v]
  exact ne (congrFun t q)

#print axioms nonzero
end
end Harborth.BasePaper.Spoke.Highest
