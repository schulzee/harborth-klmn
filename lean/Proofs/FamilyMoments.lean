import FamilyRational
import TransitiveDetector

namespace Harborth.Family.Moments
open Polynomial Harborth.Paper1
variable {K : Type} [Field K] {N d : ℕ}

theorem tests (x v : Fin N → K) (h : ∀ k ≤ d, ∑ i, v i * x i ^ k = 0)
    (p : K[X]) (hp : p.natDegree ≤ d) : ∑ i, v i * p.eval (x i) = 0 := by
  simp_rw [eval_eq_sum_range,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k hk
  have hm := h k (by have := Finset.mem_range.mp hk; omega)
  rw [← mul_zero (p.coeff k),← hm,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Given anchored zeros, only the remaining moments
    through N-1-#anchors are needed to force the whole vector to vanish. -/
theorem isolate {x : Fin N → K} (hx : Function.Injective x) (v : Fin N → K)
    (s : Finset (Fin N)) (z : ∀ i ∈ s, v i = 0)
    (h : ∀ k ≤ N-1-s.card, ∑ i, v i * x i ^ k = 0) : ∀ i, v i = 0 := by
  intro i
  by_cases hi : i ∈ s
  · exact z i hi
  let rest := (Finset.univ \ s).erase i
  let p : K[X] := ∏ j ∈ rest, (X - C (x j))
  have hp : p.natDegree ≤ N-1-s.card := by
    unfold p
    rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
    have mem : i ∈ Finset.univ \ s := by simp [hi]
    have eq : rest.card = N-s.card-1 := by
      rw [show rest = _ from rfl, Finset.card_erase_of_mem mem,Finset.card_sdiff_of_subset
        (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    simp only [natDegree_X_sub_C,Finset.sum_const,smul_eq_mul,mul_one]
    omega
  have hz := tests x v h p hp
  have nz : p.eval (x i) ≠ 0 := by
    rw [show p = _ from rfl,eval_prod]
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    simpa using sub_ne_zero.mpr (hx.ne (Ne.symm (Finset.mem_erase.mp hj).1))
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)] at hz
  · exact (mul_eq_zero.mp hz).resolve_right nz
  · intro j _ ji
    by_cases hs : j ∈ s
    · rw [z j hs, zero_mul]
    have jr : j ∈ rest := by simp [rest,ji,hs]
    unfold p
    rw [eval_prod,Finset.prod_eq_zero jr (by simp),mul_zero]

theorem affine {x : Fin N → K} (hx : Function.Injective x) (v : Fin N → K)
    (a b : Fin N) (ab : a ≠ b) (hn : 3 ≤ N)
    (h : ∀ k ≤ N-3, ∑ i, lagrangeWeight x i * v i * x i ^ k = 0) :
    ∃ c d : K, ∀ i, v i = c + x i * d := by
  let d := (v b - v a) / (x b - x a)
  let c := v a - x a * d
  let u := fun i => lagrangeWeight x i * (v i - (c + x i * d))
  have z : ∀ i ∈ ({a,b} : Finset (Fin N)), u i = 0 := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl
    · simp [u,c]
    · have hd := sub_ne_zero.mpr (hx.ne (Ne.symm ab))
      unfold u c d
      field_simp
      ring
  have id := isolate hx u {a,b} z
  have van : ∀ i, u i = 0 := by
    apply id
    intro k hk
    have hc : ({a,b} : Finset (Fin N)).card = 2 := by simp [ab]
    rw [hc] at hk
    let p : K[X] := (C c + X * C d) * X^k
    have hp : p.natDegree ≤ N-2 := by
      have hd : (X * C d).natDegree ≤ 1 := by simpa using natDegree_mul_C_le X d
      have ht : (C c + X * C d).natDegree ≤ 1 :=
        (natDegree_add_le _ _).trans (max_le (by simp) hd)
      exact natDegree_mul_le.trans (by rw [natDegree_X_pow]; omega)
    have hzero := sum_lagrange_eq_zero hx (by omega) hp
    calc
      _ = (∑ i, lagrangeWeight x i * v i * x i ^ k) -
          ∑ i, lagrangeWeight x i * p.eval (x i) := by
        rw [← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp [u,p]; ring
      _ = 0 := by rw [h k (by omega),hzero,sub_zero]
  exact ⟨c,d,fun i => sub_eq_zero.mp ((mul_eq_zero.mp (van i)).resolve_left
    (lagrangeWeight_ne_zero hx i))⟩


/-- All N moments determine a vector. -/
theorem full {x : Fin N → K} (hx : Function.Injective x) (v : Fin N → K)
    (h : ∀ k ≤ N-1, ∑ i, v i * x i ^ k = 0) : ∀ i, v i = 0 :=
  isolate hx v ∅ (by simp) (by simpa using h)

/-- N-1 moments leave exactly the weight vector. -/
theorem oneFree {x : Fin N → K} (hx : Function.Injective x) (v : Fin N → K)
    (a : Fin N) (hn : 2 ≤ N) (h : ∀ k ≤ N-2, ∑ i, v i * x i ^ k = 0) :
    ∃ c : K, ∀ i, v i = lagrangeWeight x i * c := by
  let c := v a / lagrangeWeight x a
  let u := fun i => v i - lagrangeWeight x i * c
  have z : ∀ i ∈ ({a} : Finset (Fin N)), u i = 0 := by
    simp [u,c]
    have nz := lagrangeWeight_ne_zero hx a
    field_simp
    ring
  have zero : ∀ i, u i = 0 := by
    apply isolate hx u {a} z
    intro k hk
    have hc : ({a} : Finset (Fin N)).card = 1 := by simp
    rw [hc] at hk
    have hxk := sum_lagrange_eq_zero hx hn
      (show (X^k : K[X]).natDegree ≤ N-2 from by rw [natDegree_X_pow]; omega)
    calc
      _ = (∑ i, v i * x i^k) - (∑ i, lagrangeWeight x i * (X^k).eval (x i)) * c := by
        rw [Finset.sum_mul,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        simp [u]; ring
      _ = 0 := by rw [h k (by omega),hxk,zero_mul,sub_zero]
  exact ⟨c,fun i => sub_eq_zero.mp (zero i)⟩

/-- §6, equation (rhoc). The transpose test family indexed by p,q
    can be arbitrary. The two ranges are kept separate. -/
theorem rhoc {x : Fin 11 → K} (hx : Function.Injective x) (R : Fin 11 → ℕ → ℕ → K)
    (tests : ∀ p q k : ℕ, q ≤ 3 → ((p ≤ 3 ∧ k ≤ 10) ∨ (p = 4 ∧ k ≤ 9)) →
      ∑ i, (lagrangeWeight x i)^2 * x i^k * R i p q = 0) :
    (∀ i p q, p ≤ 3 → q ≤ 3 → R i p q = 0) ∧
      ∃ ρ : Fin 4 → K, ∀ i (q : Fin 4), R i 4 q.val = (lagrangeWeight x i)⁻¹ * ρ q := by
  have test (p q k : ℕ) (hq : q ≤ 3) (hp : (p ≤ 3 ∧ k ≤ 10) ∨ (p = 4 ∧ k ≤ 9)) :
      ∑ i, (lagrangeWeight x i)^2 * R i p q * x i^k = 0 := by
    convert tests p q k hq hp using 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  constructor
  · intro i p q hp hq
    have val := full hx (fun i => (lagrangeWeight x i)^2 * R i p q)
      (fun k hk => test p q k hq (.inl ⟨hp,hk⟩)) i
    exact (mul_eq_zero.mp val).resolve_left (pow_ne_zero _ (lagrangeWeight_ne_zero hx i))
  · have lemmaQ (q : Fin 4) := oneFree hx (fun i => (lagrangeWeight x i)^2 * R i 4 q.val)
      0 (by decide) (fun k hk => test 4 q.val k (by omega) (.inr ⟨rfl,hk⟩))
    choose ρ hr using lemmaQ
    refine ⟨ρ,?_⟩
    intro i q
    have nz := lagrangeWeight_ne_zero hx i
    have eq := hr q i
    rw [pow_two, mul_assoc] at eq
    have a := mul_left_cancel₀ nz eq
    rw [← a, ← mul_assoc, inv_mul_cancel₀ nz,one_mul]

#print axioms affine
#print axioms rhoc
end Harborth.Family.Moments
