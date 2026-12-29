/-
Harborth Conjecture — Main Conjecture Core Infrastructure (`HarborthCore.lean`)

Formalizes the exact arithmetic, combinatorial reductions, and inductive assembly
used across the all-`n` Harborth conjecture proof program for `K_{3,3,n}`, `K_{3,4,n}`,
`K_{4,4,4}`, and asymptotic `iocr(K_{n,n,n})`:
  1. Exact Zarankiewicz `z(k)`, `Z(M, N)` and Harborth `H(l, m, n)` formulas,
     parity closed forms, and two-step difference identities (`6n - 6`, `9n - 8`).
  2. Tripartite drawing decomposition (`X0 + X1 + X2`), single-vertex deletion,
     and pair-deletion identities.
  3. Theorem 3.1 (`iocr(K_{3,3,n}) >= Z(6, n) + 2n + 1` for all `n >= 1`).
  4. Lemma 3.2 (Pair-Deletion Reduction for both `K_{3,3,n}` and `K_{3,4,n}`):
     eliminates `min x2 = 0` (inductively) and `min x2 >= 3` (unconditionally for `K_{3,3,n}`).
  5. Corollary 6.4 (`iocr(K_{4,4,4}) >= 60` from `iocr(K_{3,4,4}) >= 40`).
  6. Exact rational asymptotic `iocr` averaging lemmas (`178/243` from `K_{3,4,5} = 62`,
     plus the general 2-variable linear combination lemma).
  7. Master All-`n` Induction Schema combining base cases `n = 1, 2, 3`,
     Even-Step Closure (Corollary 5.23), and Odd-Step Closure split by odd `X0 in {1, 3, 5, >= 7}`.

Zero `sorry`, zero custom axioms.
-/

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open scoped BigOperators

namespace Harborth.MainConjecture

/-! ### 1. Exact Zarankiewicz and Harborth Formulas -/

/-- Zarankiewicz factor `z(k) = floor(k/2) * floor((k-1)/2)`. -/
def z (k : ℕ) : ℕ := (k / 2) * ((k - 1) / 2)

/-- Zarankiewicz number `Z(M, N) = z(M) * z(N)`. -/
def Z (M N : ℕ) : ℕ := z M * z N

/-- Harborth's conjectured crossing number formula `H(l, m, n) = A(l, m, n)`. -/
def H (l m n : ℕ) : ℕ :=
  z m * z n + z l * (m * n / 2) +
  z l * z n + z m * (l * n / 2) +
  z l * z m + z n * (l * m / 2)

lemma z_three : z 3 = 1 := rfl
lemma z_four : z 4 = 2 := rfl
lemma z_six : z 6 = 6 := rfl
lemma z_seven : z 7 = 9 := rfl

lemma z_even (r : ℕ) : z (2 * r) = r * (r - 1) := by
  unfold z
  have h1 : 2 * r / 2 = r := by omega
  have h2 : (2 * r - 1) / 2 = r - 1 := by omega
  rw [h1, h2]

lemma z_odd (r : ℕ) : z (2 * r + 1) = r * r := by
  unfold z
  have h1 : (2 * r + 1) / 2 = r := by omega
  have h2 : (2 * r + 1 - 1) / 2 = r := by omega
  rw [h1, h2]

theorem Z_six_even (r : ℕ) : Z 6 (2 * r) = 6 * r ^ 2 - 6 * r := by
  unfold Z; rw [z_six, z_even]
  rcases r with _ | r
  · simp
  · have h1 : 6 * ((r + 1) * r) = 6 * (r + 1) ^ 2 - 6 * (r + 1) := by
      have : 6 * ((r + 1) * r) + 6 * (r + 1) = 6 * (r + 1) ^ 2 := by ring
      omega
    simpa [Nat.add_sub_cancel] using h1

theorem Z_six_odd (r : ℕ) : Z 6 (2 * r + 1) = 6 * r ^ 2 := by
  unfold Z; rw [z_six, z_odd]; ring

theorem Z_seven_even (r : ℕ) : Z 7 (2 * r) = 9 * r ^ 2 - 9 * r := by
  unfold Z; rw [z_seven, z_even]
  rcases r with _ | r
  · simp
  · have h1 : 9 * ((r + 1) * r) = 9 * (r + 1) ^ 2 - 9 * (r + 1) := by
      have : 9 * ((r + 1) * r) + 9 * (r + 1) = 9 * (r + 1) ^ 2 := by ring
      omega
    simpa [Nat.add_sub_cancel] using h1

theorem Z_seven_odd (r : ℕ) : Z 7 (2 * r + 1) = 9 * r ^ 2 := by
  unfold Z; rw [z_seven, z_odd]; ring

theorem H_33_even (r : ℕ) : H 3 3 (2 * r) = 6 * r ^ 2 + 1 := by
  unfold H; rw [z_three, z_even]
  have hd1 : 3 * (2 * r) / 2 = 3 * r := by omega
  have hd2 : 3 * 3 / 2 = 4 := rfl
  rw [hd1, hd2]
  rcases r with _ | r
  · simp
  · simp only [Nat.add_sub_cancel]
    ring

theorem H_33_odd (r : ℕ) : H 3 3 (2 * r + 1) = 6 * r ^ 2 + 6 * r + 3 := by
  unfold H; rw [z_three, z_odd]
  have hd1 : 3 * (2 * r + 1) / 2 = 3 * r + 1 := by omega
  have hd2 : 3 * 3 / 2 = 4 := rfl
  rw [hd1, hd2]
  ring

theorem H_33_ceil_formula (n : ℕ) : H 3 3 n = 1 + (3 * n ^ 2 + 1) / 2 := by
  rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have h2 : r + r = 2 * r := by omega
    rw [h2, H_33_even]
    have : (3 * (2 * r) ^ 2 + 1) / 2 = 6 * r ^ 2 := by
      have hsq : 3 * (2 * r) ^ 2 + 1 = 2 * (6 * r ^ 2) + 1 := by ring
      omega
    omega
  · rw [H_33_odd]
    have : (3 * (2 * r + 1) ^ 2 + 1) / 2 = 6 * r ^ 2 + 6 * r + 2 := by
      have hsq : 3 * (2 * r + 1) ^ 2 + 1 = 2 * (6 * r ^ 2 + 6 * r + 2) := by ring
      omega
    omega

theorem H_33_diff (n : ℕ) (hn : 3 ≤ n) : H 3 3 n = H 3 3 (n - 2) + (6 * n - 6) := by
  rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have hr : 2 ≤ r := by omega
    have h1 : r + r = 2 * r := by omega
    have h2 : 2 * r - 2 = 2 * (r - 1) := by omega
    rw [h1, h2, H_33_even, H_33_even]
    rcases r with _ | _ | r; · omega
    · omega
    · simp only [Nat.add_sub_cancel]
      have : 6 * (r + 2) ^ 2 + 1 = 6 * (r + 1) ^ 2 + 1 + (6 * (2 * (r + 2)) - 6) := by
        have hlin : 6 * (2 * (r + 2)) - 6 = 12 * r + 18 := by omega
        rw [hlin]; ring
      exact this
  · have hr : 1 ≤ r := by omega
    have h2 : 2 * r + 1 - 2 = 2 * (r - 1) + 1 := by omega
    rw [h2, H_33_odd, H_33_odd]
    rcases r with _ | r; · omega
    · simp only [Nat.add_sub_cancel]
      have hlin : 6 * (2 * (r + 1) + 1) - 6 = 12 * r + 12 := by omega
      rw [hlin]; ring

theorem H_34_even (r : ℕ) : H 3 4 (2 * r) = 9 * r ^ 2 + r + 2 := by
  unfold H; rw [z_three, z_four, z_even]
  have hd1 : 4 * (2 * r) / 2 = 4 * r := by omega
  have hd2 : 3 * (2 * r) / 2 = 3 * r := by omega
  have hd3 : 3 * 4 / 2 = 6 := rfl
  rw [hd1, hd2, hd3]
  rcases r with _ | r
  · simp
  · simp only [Nat.add_sub_cancel]; ring

theorem H_34_odd (r : ℕ) : H 3 4 (2 * r + 1) = 9 * r ^ 2 + 10 * r + 6 := by
  unfold H; rw [z_three, z_four, z_odd]
  have hd1 : 4 * (2 * r + 1) / 2 = 4 * r + 2 := by omega
  have hd2 : 3 * (2 * r + 1) / 2 = 3 * r + 1 := by omega
  have hd3 : 3 * 4 / 2 = 6 := rfl
  rw [hd1, hd2, hd3]; ring

theorem H_34_diff (n : ℕ) (hn : 3 ≤ n) : H 3 4 n = H 3 4 (n - 2) + (9 * n - 8) := by
  rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have h1 : r + r = 2 * r := by omega
    have h2 : 2 * r - 2 = 2 * (r - 1) := by omega
    rw [h1, h2, H_34_even, H_34_even]
    rcases r with _ | _ | r; · omega
    · omega
    · simp only [Nat.add_sub_cancel]
      have hlin : 9 * (2 * (r + 2)) - 8 = 18 * r + 28 := by omega
      rw [hlin]; ring
  · have h2 : 2 * r + 1 - 2 = 2 * (r - 1) + 1 := by omega
    rw [h2, H_34_odd, H_34_odd]
    rcases r with _ | r; · omega
    · simp only [Nat.add_sub_cancel]
      have hlin : 9 * (2 * (r + 1) + 1) - 8 = 18 * r + 19 := by omega
      rw [hlin]; ring

/-- Exact Harborth benchmark values for `K_{3,3,1..10}`, `K_{3,4,4..7}`, and `K_{4,4,4}`. -/
theorem H_exact_benchmarks :
    H 3 3 1 = 3 ∧ H 3 3 2 = 7 ∧ H 3 3 3 = 15 ∧ H 3 3 4 = 25 ∧ H 3 3 5 = 39 ∧
    H 3 3 6 = 55 ∧ H 3 3 7 = 75 ∧ H 3 3 8 = 97 ∧ H 3 3 9 = 123 ∧ H 3 3 10 = 151 ∧
    H 3 4 4 = 40 ∧ H 3 4 5 = 62 ∧ H 3 4 6 = 86 ∧ H 3 4 7 = 117 ∧ H 4 4 4 = 60 := by
  decide

/-! ### 2. Tripartite Drawing Decomposition (`X0 + X1 + X2`) and Deletions -/

/-- Crossing-count decomposition of a drawing of `K_{l, m, n}` along the third part `C = Fin n`. -/
structure TripartiteDrawing (n : ℕ) where
  X₀ : ℕ
  x₁ : Fin n → ℕ
  x₂ : Fin n → Fin n → ℕ
  x₂_symm : ∀ u v, x₂ u v = x₂ v u
  x₂_diag : ∀ u, x₂ u u = 0

namespace TripartiteDrawing

variable {n : ℕ} (D : TripartiteDrawing n)

/-- Total crossings involving exactly one vertex of `C`. -/
def X₁ : ℕ := ∑ c : Fin n, D.x₁ c

/-- Crossing degree of `u ∈ C` against `C \ {u}` (sum of `x₂(u, v)`). -/
def d₂ (u : Fin n) : ℕ := ∑ v : Fin n, D.x₂ u v

/-- Double sum `∑_u ∑_v x₂(u, v)` equals twice the unordered pair sum `X₂`. -/
lemma double_sum_x₂_even : Even (∑ u : Fin n, ∑ v : Fin n, D.x₂ u v) := by
  have hpart : ∀ (S : Finset (Fin n)), Even (∑ u ∈ S, ∑ v ∈ S, D.x₂ u v) := by
    intro S
    induction S using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      have h1 : (∑ u ∈ insert a s, ∑ v ∈ insert a s, D.x₂ u v) =
          D.x₂ a a + (∑ v ∈ s, D.x₂ a v) + (∑ u ∈ s, D.x₂ u a) + (∑ u ∈ s, ∑ v ∈ s, D.x₂ u v) := by
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have hinner : (∑ u ∈ s, ∑ v ∈ insert a s, D.x₂ u v) =
            (∑ u ∈ s, D.x₂ u a) + (∑ u ∈ s, ∑ v ∈ s, D.x₂ u v) := by
          simp_rw [Finset.sum_insert ha, Finset.sum_add_distrib]
        rw [hinner]; omega
      have hsym : (∑ u ∈ s, D.x₂ u a) = ∑ v ∈ s, D.x₂ a v :=
        Finset.sum_congr rfl (fun u _ => D.x₂_symm u a)
      rw [h1, D.x₂_diag a, zero_add, hsym]
      rcases ih with ⟨k, hk⟩
      exact ⟨(∑ v ∈ s, D.x₂ a v) + k, by omega⟩
  exact hpart Finset.univ

/-- Total crossings involving two vertices of `C` (`iocr(K_{l+m, n})`). -/
def X₂ : ℕ := (∑ u : Fin n, ∑ v : Fin n, D.x₂ u v) / 2

lemma two_mul_X₂ : 2 * D.X₂ = ∑ u : Fin n, ∑ v : Fin n, D.x₂ u v := by
  unfold X₂
  rcases D.double_sum_x₂_even with ⟨k, hk⟩
  omega

/-- Total independent odd crossing count `X₀ + X₁ + X₂`. -/
def total : ℕ := D.X₀ + D.X₁ + D.X₂

lemma sum_d₂_eq_two_X₂ : (∑ u : Fin n, D.d₂ u) = 2 * D.X₂ :=
  D.two_mul_X₂.symm

/-- Induced drawing after deleting one vertex `u ∈ Fin (n + 1)` from `C`. -/
def delOne {m : ℕ} (D : TripartiteDrawing (m + 1)) (u : Fin (m + 1)) : TripartiteDrawing m where
  X₀ := D.X₀
  x₁ i := D.x₁ (u.succAbove i)
  x₂ i j := D.x₂ (u.succAbove i) (u.succAbove j)
  x₂_symm _ _ := D.x₂_symm _ _
  x₂_diag _ := D.x₂_diag _

lemma total_eq_delOne_add {m : ℕ} (D : TripartiteDrawing (m + 1)) (u : Fin (m + 1)) :
    D.total = (D.delOne u).total + D.x₁ u + D.d₂ u := by
  have hX0 : (D.delOne u).X₀ = D.X₀ := rfl
  have hX1 : D.X₁ = (D.delOne u).X₁ + D.x₁ u := by
    change (∑ c : Fin (m + 1), D.x₁ c) = (∑ c : Fin m, D.x₁ (u.succAbove c)) + D.x₁ u
    rw [Fin.sum_univ_succAbove _ u]; omega
  have hX2 : 2 * D.X₂ = 2 * (D.delOne u).X₂ + 2 * D.d₂ u := by
    rw [D.two_mul_X₂, (D.delOne u).two_mul_X₂]
    unfold delOne d₂
    rw [Fin.sum_univ_succAbove _ u]
    simp_rw [Fin.sum_univ_succAbove _ u]
    rw [Finset.sum_add_distrib, D.x₂_diag u]
    have hsym : (∑ i : Fin m, D.x₂ (u.succAbove i) u) = ∑ i : Fin m, D.x₂ u (u.succAbove i) :=
      Finset.sum_congr rfl (fun i _ => D.x₂_symm _ _)
    rw [hsym]; omega
  unfold total
  omega

/-- Induced drawing after deleting two distinct vertices `u ≠ v` from `C = Fin (m + 2)`. -/
noncomputable def delPair {m : ℕ} (D : TripartiteDrawing (m + 2)) (u v : Fin (m + 2))
    (huv : u ≠ v) : TripartiteDrawing m :=
  let v' : Fin (m + 1) := Classical.choose (Fin.exists_succAbove_eq huv.symm)
  (D.delOne u).delOne v'

/-- Exact crossing count removed when deleting two distinct vertices `u ≠ v`. -/
theorem total_eq_delPair_add {m : ℕ} (D : TripartiteDrawing (m + 2)) (u v : Fin (m + 2))
    (huv : u ≠ v) :
    D.total = (D.delPair u v huv).total + D.x₁ u + D.x₁ v + D.x₂ u v +
      ∑ w ∈ (Finset.univ.erase u).erase v, (D.x₂ u w + D.x₂ v w) := by
  have h1 := D.total_eq_delOne_add u
  let v' : Fin (m + 1) := Classical.choose (Fin.exists_succAbove_eq huv.symm)
  have hv_eq : u.succAbove v' = v := Classical.choose_spec (Fin.exists_succAbove_eq huv.symm)
  have h2 := (D.delOne u).total_eq_delOne_add v'
  have hdel_x1 : (D.delOne u).x₁ v' = D.x₁ v := by
    change D.x₁ (u.succAbove v') = D.x₁ v
    rw [hv_eq]
  have hd2_u : D.d₂ u = D.x₂ u v + ∑ w ∈ (Finset.univ.erase u).erase v, D.x₂ u w := by
    unfold d₂
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), D.x₂_diag u, zero_add]
    have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    rw [← Finset.add_sum_erase _ _ hv_mem]
  have hd2_v : (D.delOne u).d₂ v' = ∑ w ∈ (Finset.univ.erase u).erase v, D.x₂ v w := by
    change (∑ j : Fin (m + 1), D.x₂ (u.succAbove v') (u.succAbove j)) = _
    simp_rw [hv_eq]
    have hbij : (∑ j : Fin (m + 1), D.x₂ v (u.succAbove j)) =
        ∑ w ∈ Finset.univ.erase u, D.x₂ v w := by
      have htot := Fin.sum_univ_succAbove (fun w => D.x₂ v w) u
      have her := Finset.add_sum_erase Finset.univ (fun w => D.x₂ v w) (Finset.mem_univ u)
      rw [htot] at her; omega
    rw [hbij]
    have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
    rw [← Finset.add_sum_erase _ _ hv_mem, D.x₂_diag v, zero_add]
  have hsum_add : (∑ w ∈ (Finset.univ.erase u).erase v, (D.x₂ u w + D.x₂ v w)) =
      (∑ w ∈ (Finset.univ.erase u).erase v, D.x₂ u w) +
      (∑ w ∈ (Finset.univ.erase u).erase v, D.x₂ v w) := Finset.sum_add_distrib
  have hdp : D.delPair u v huv = (D.delOne u).delOne v' := rfl
  rw [hdp]; omega

end TripartiteDrawing

/-! ### 3. Theorem 3.1: `iocr(K_{3,3,n}) >= Z(6, n) + 2n + 1` for ALL `n >= 1` -/

/-- Exact increment `Z(6, n + 1) <= Z(6, n) + 3 * n` for all `n >= 1`. -/
lemma Z_six_step_le (n : ℕ) (hn : 1 ≤ n) : Z 6 (n + 1) ≤ Z 6 n + 3 * n := by
  rcases Nat.even_or_odd n with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have hr : 1 ≤ r := by omega
    have h1 : r + r = 2 * r := by omega
    rw [h1, Z_six_odd, Z_six_even]
    have hge : 6 * r ≤ 6 * r ^ 2 := by nlinarith
    omega
  · have h1 : 2 * r + 1 + 1 = 2 * (r + 1) := by omega
    rw [h1, Z_six_even, Z_six_odd]
    have h2 : 6 * (r + 1) ^ 2 - 6 * (r + 1) = 6 * r ^ 2 + 6 * r := by
      have : 6 * r ^ 2 + 6 * r + 6 * (r + 1) = 6 * (r + 1) ^ 2 := by ring
      omega
    omega

/-- **Theorem 3.1 (All-`n` `iocr(K_{3,3,n})` lower bound).**
For every `n >= 1`, any drawing `D` of `K_{3,3,n}` whose subdrawings obey:
  - `K_{3,3}` parity (`X₀` odd),
  - `K_{3,3,1}` lower bound (`X₀ + x₁(u) >= 3`),
  - Lemma Q (`x₁(u) + x₁(v) + x₂(u, v) >= 6` for `u ≠ v`),
  - `[SS] Theorem 2` (`X₂ >= Z(6, n)`), and
  - inductive bound on `D - u` (`(D.delOne u).total >= Z(6, n - 1) + 2(n - 1) + 1`),
satisfies `D.total >= Z(6, n) + 2n + 1`. -/
theorem thm_3_1_k33n_step {m : ℕ} (hm : 2 ≤ m) (D : TripartiteDrawing (m + 1))
    (hodd : D.X₀ % 2 = 1)
    (hk331 : ∀ u : Fin (m + 1), 3 ≤ D.X₀ + D.x₁ u)
    (hQ : ∀ u v : Fin (m + 1), u ≠ v → 6 ≤ D.x₁ u + D.x₁ v + D.x₂ u v)
    (hSS : Z 6 (m + 1) ≤ D.X₂)
    (hind : ∀ u : Fin (m + 1), Z 6 m + 2 * m + 1 ≤ (D.delOne u).total) :
    Z 6 (m + 1) + 2 * (m + 1) + 1 ≤ D.total := by
  have hX0_ge1 : 1 ≤ D.X₀ := by omega
  by_cases hall : ∀ u : Fin (m + 1), 2 ≤ D.x₁ u
  · have hX1 : 2 * (m + 1) ≤ D.X₁ := by
      unfold TripartiteDrawing.X₁
      calc 2 * (m + 1) = ∑ _u : Fin (m + 1), 2 := by simp [mul_comm]
        _ ≤ ∑ u : Fin (m + 1), D.x₁ u := Finset.sum_le_sum (fun u _ => hall u)
    unfold TripartiteDrawing.total; omega
  · push Not at hall
    rcases hall with ⟨u, hu1⟩
    have hX0_ge3 : 3 ≤ D.X₀ := by
      have := hk331 u; omega
    by_cases hX1_ge : 2 * m ≤ D.X₁
    · unfold TripartiteDrawing.total; omega
    · -- Sum Lemma Q over all `v ≠ u`
      have hsumQ : 6 * m ≤ (∑ v ∈ Finset.univ.erase u, (D.x₁ u + D.x₁ v + D.x₂ u v)) := by
        calc 6 * m = ∑ _v ∈ Finset.univ.erase u, 6 := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
                  Finset.card_univ, Fintype.card_fin]; simp [mul_comm]
          _ ≤ ∑ v ∈ Finset.univ.erase u, (D.x₁ u + D.x₁ v + D.x₂ u v) :=
              Finset.sum_le_sum (fun v hv => hQ u v (Finset.ne_of_mem_erase hv).symm)
      have hsplit : (∑ v ∈ Finset.univ.erase u, (D.x₁ u + D.x₁ v + D.x₂ u v)) =
          m * D.x₁ u + (D.X₁ - D.x₁ u) + D.d₂ u := by
        have h1 : (∑ v ∈ Finset.univ.erase u, (D.x₁ u + D.x₁ v + D.x₂ u v)) =
            (∑ _v ∈ Finset.univ.erase u, D.x₁ u) +
            (∑ v ∈ Finset.univ.erase u, D.x₁ v) +
            (∑ v ∈ Finset.univ.erase u, D.x₂ u v) := by
          simp_rw [Finset.sum_add_distrib]
        have h2 : (∑ _v ∈ Finset.univ.erase u, D.x₁ u) = m * D.x₁ u := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
              Finset.card_univ, Fintype.card_fin]; simp
        have h3 : D.x₁ u + (∑ v ∈ Finset.univ.erase u, D.x₁ v) = D.X₁ :=
          Finset.add_sum_erase Finset.univ D.x₁ (Finset.mem_univ u)
        have h4 : (∑ v ∈ Finset.univ.erase u, D.x₂ u v) = D.d₂ u := by
          unfold TripartiteDrawing.d₂
          have := Finset.add_sum_erase Finset.univ (fun v => D.x₂ u v) (Finset.mem_univ u)
          rw [D.x₂_diag u, zero_add] at this; exact this
        rw [h1, h2, h4]; omega
      have hdel_gain : 3 * (m + 1) ≤ D.x₁ u + D.d₂ u := by
        have hx1_le : D.x₁ u ≤ 1 := by omega
        have hmul : (m - 2) * D.x₁ u ≤ m - 2 := by nlinarith
        have hX1_ge_u : D.x₁ u ≤ D.X₁ := by
          unfold TripartiteDrawing.X₁
          have := Finset.add_sum_erase Finset.univ D.x₁ (Finset.mem_univ u); omega
        have : m * D.x₁ u = 2 * D.x₁ u + (m - 2) * D.x₁ u := by
          have : m = 2 + (m - 2) := by omega
          nth_rw 1 [this]; ring
        omega
      have hstep := Z_six_step_le m (by omega)
      have htot := D.total_eq_delOne_add u
      have hind_u := hind u
      omega

/-! ### 4. Lemma 3.2: Pair-Deletion Reduction for `K_{3,3,n}` and `K_{3,4,n}` -/

/-- **Lemma 3.2(1) (`K_{3,3,n}`, Case `m = 0`):**
Under `iocr(K_{3,3,n-2}) >= H(3,3,n-2)`, Lemma Q (`x₁(u) + x₁(v) + x₂(u,v) >= 6`),
and `iocr(K_{6,3}) >= 6`, any drawing with `D.total < H(3,3,n)` must have `x₂(u, v) >= 1`
for every distinct pair `u ≠ v`. -/
theorem lemma_3_2_k33n_pair_pos {m : ℕ} (hm : 1 ≤ m) (D : TripartiteDrawing (m + 2))
    (u v : Fin (m + 2)) (huv : u ≠ v)
    (hlt : D.total < H 3 3 (m + 2))
    (hind : H 3 3 m ≤ (D.delPair u v huv).total)
    (hQ : 6 ≤ D.x₁ u + D.x₁ v + D.x₂ u v)
    (hk63 : ∀ w : Fin (m + 2), w ≠ u → w ≠ v → 6 ≤ D.x₂ u w + D.x₂ v w + D.x₂ u v) :
    1 ≤ D.x₂ u v := by
  by_contra h0
  have hx20 : D.x₂ u v = 0 := by omega
  have hsum : 6 * m ≤ ∑ w ∈ (Finset.univ.erase u).erase v, (D.x₂ u w + D.x₂ v w) := by
    have hcard : ((Finset.univ.erase u).erase v).card = m := by
      have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
      rw [Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem (Finset.mem_univ u),
          Finset.card_univ, Fintype.card_fin]; omega
    calc 6 * m = ∑ _w ∈ (Finset.univ.erase u).erase v, 6 := by
          rw [Finset.sum_const, hcard]; simp [mul_comm]
      _ ≤ ∑ w ∈ (Finset.univ.erase u).erase v, (D.x₂ u w + D.x₂ v w) := by
          refine Finset.sum_le_sum (fun w hw => ?_)
          have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
          have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
          have := hk63 w hwu hwv; omega
  have htot := D.total_eq_delPair_add u v huv
  have hdiff := H_33_diff (m + 2) (by omega)
  simp only [Nat.add_sub_cancel] at hdiff
  omega

/-- **Lemma 3.2(2) (`K_{3,3,n}`, Case `m >= 3`, UNCONDITIONAL):**
With NO induction and NO `K_{6,n}` bound, if `X₀ >= 1`, Lemma Q holds for all `u ≠ v`,
and `x₂(u, v) >= 3` for all `u ≠ v`, then `D.total >= H(3, 3, n)`. -/
theorem lemma_3_2_k33n_min_ge_three {n : ℕ} (hn : 2 ≤ n) (D : TripartiteDrawing n)
    (hX0 : 1 ≤ D.X₀)
    (hQ : ∀ u v : Fin n, u ≠ v → 6 ≤ D.x₁ u + D.x₁ v + D.x₂ u v)
    (hge3 : ∀ u v : Fin n, u ≠ v → 3 ≤ D.x₂ u v) :
    H 3 3 n ≤ D.total := by
  -- Sum `(n - 2) * x₂(u,v) + (x₁(u) + x₁(v) + x₂(u,v)) >= 3(n - 2) + 6 = 3n` over all ordered `u ≠ v`
  have hpair : ∀ u : Fin n, ∀ v ∈ Finset.univ.erase u,
      3 * n ≤ (n - 2) * D.x₂ u v + (D.x₁ u + D.x₁ v + D.x₂ u v) := by
    intro u v hv
    have huv : u ≠ v := (Finset.ne_of_mem_erase hv).symm
    have h1 := hQ u v huv
    have h2 := hge3 u v huv
    have : 3 * (n - 2) ≤ (n - 2) * D.x₂ u v := by nlinarith
    omega
  have hsum_lb : 3 * n * (n * (n - 1)) ≤
      ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, ((n - 2) * D.x₂ u v + (D.x₁ u + D.x₁ v + D.x₂ u v)) := by
    calc 3 * n * (n * (n - 1))
        = ∑ _u : Fin n, ∑ _v ∈ Finset.univ.erase _u, (3 * n) := by
            have hinner : ∀ u : Fin n, (∑ _v ∈ Finset.univ.erase u, (3 * n)) = (n - 1) * (3 * n) := fun u => by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u),
                  Finset.card_univ, Fintype.card_fin]; simp
            simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
            simp only [smul_eq_mul]; ring
      _ ≤ _ := Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun v hv => hpair u v hv))
  -- Evaluate the RHS exactly: `2 * (n - 1) * (D.X₁ + D.X₂)`
  have hsum_x2 : (∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, D.x₂ u v) = 2 * D.X₂ := by
    rw [D.two_mul_X₂]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    have := Finset.add_sum_erase Finset.univ (fun v => D.x₂ u v) (Finset.mem_univ u)
    rw [D.x₂_diag u, zero_add] at this; exact this
  have hsum_x1 : (∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, (D.x₁ u + D.x₁ v)) = 2 * (n - 1) * D.X₁ := by
    have h1 : ∀ u : Fin n, (∑ v ∈ Finset.univ.erase u, (D.x₁ u + D.x₁ v)) =
        (n - 1) * D.x₁ u + (D.X₁ - D.x₁ u) := fun u => by
      rw [Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
      have htot := Finset.add_sum_erase Finset.univ D.x₁ (Finset.mem_univ u)
      change (n - 1) * D.x₁ u + ∑ v ∈ Finset.univ.erase u, D.x₁ v = (n - 1) * D.x₁ u + (D.X₁ - D.x₁ u)
      unfold TripartiteDrawing.X₁ at *; omega
    have hle : ∀ u : Fin n, D.x₁ u ≤ D.X₁ := fun u => by
      unfold TripartiteDrawing.X₁
      have := Finset.add_sum_erase Finset.univ D.x₁ (Finset.mem_univ u); omega
    have h2 : (∑ u : Fin n, (D.X₁ - D.x₁ u)) + D.X₁ = n * D.X₁ := by
      have := Finset.sum_add_distrib (s := Finset.univ) (f := fun u : Fin n => D.X₁ - D.x₁ u) (g := D.x₁)
      have hcongr : (∑ u : Fin n, (D.X₁ - D.x₁ u + D.x₁ u)) = n * D.X₁ := by
        have hpt : ∀ u ∈ (Finset.univ : Finset (Fin n)), D.X₁ - D.x₁ u + D.x₁ u = D.X₁ :=
          fun u _ => Nat.sub_add_cancel (hle u)
        rw [Finset.sum_congr rfl hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin]; simp
      unfold TripartiteDrawing.X₁ at *; omega
    simp_rw [h1]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    change (n - 1) * D.X₁ + (∑ u : Fin n, (D.X₁ - D.x₁ u)) = 2 * (n - 1) * D.X₁
    have hmul : (n - 1) * D.X₁ + D.X₁ = n * D.X₁ := by
      rcases n with _ | n; · omega
      · simp only [Nat.add_sub_cancel]; ring
    have h2m : 2 * (n - 1) * D.X₁ = (n - 1) * D.X₁ + (n - 1) * D.X₁ := by ring
    omega
  have hrhs_eq : (∑ u : Fin n, ∑ v ∈ Finset.univ.erase u,
        ((n - 2) * D.x₂ u v + (D.x₁ u + D.x₁ v + D.x₂ u v))) =
      2 * (n - 1) * (D.X₁ + D.X₂) := by
    have hrew : ∀ u : Fin n, ∀ v ∈ Finset.univ.erase u,
        (n - 2) * D.x₂ u v + (D.x₁ u + D.x₁ v + D.x₂ u v) =
        (n - 1) * D.x₂ u v + (D.x₁ u + D.x₁ v) := fun u v _ => by
      rcases n with _ | _ | k; · omega
      · omega
      · have h1 : k + 1 + 1 - 2 = k := by omega
        have h2 : k + 1 + 1 - 1 = k + 1 := by omega
        rw [h1, h2]; ring
    calc _ = ∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, ((n - 1) * D.x₂ u v + (D.x₁ u + D.x₁ v)) :=
              Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (hrew u))
      _ = (n - 1) * (∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, D.x₂ u v) +
          (∑ u : Fin n, ∑ v ∈ Finset.univ.erase u, (D.x₁ u + D.x₁ v)) := by
            simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (n - 1) * (2 * D.X₂) + 2 * (n - 1) * D.X₁ := by rw [hsum_x2, hsum_x1]
      _ = 2 * (n - 1) * (D.X₁ + D.X₂) := by ring
  rw [hrhs_eq] at hsum_lb
  have h1 : 3 * n ^ 2 ≤ 2 * (D.X₁ + D.X₂) := by
    have hn1 : 0 < n - 1 := by omega
    have hmul : (n - 1) * (3 * n ^ 2) ≤ (n - 1) * (2 * (D.X₁ + D.X₂)) := by
      have hl : (n - 1) * (3 * n ^ 2) = 3 * n * (n * (n - 1)) := by ring
      have hr : (n - 1) * (2 * (D.X₁ + D.X₂)) = 2 * (n - 1) * (D.X₁ + D.X₂) := by ring
      omega
    exact Nat.le_of_mul_le_mul_left hmul hn1
  rw [H_33_ceil_formula]
  unfold TripartiteDrawing.total
  omega

/-- **Lemma 3.2 for `K_{3,4,n}` (Pair Positivity, ALL `n >= 3`):**
Under `iocr(K_{3,4,n-2}) >= H(3,4,n-2)`, `Lemma Q34_0` (`x₂(u, v) = 0 -> x₁(u) + x₁(v) >= 10`),
and `iocr(K_{7,3}) >= 9`, any drawing with `D.total < H(3,4,n)` has `x₂(u, v) >= 1` for all `u ≠ v`. -/
theorem lemma_3_2_k34n_pair_pos {m : ℕ} (hm : 1 ≤ m) (D : TripartiteDrawing (m + 2))
    (u v : Fin (m + 2)) (huv : u ≠ v)
    (hlt : D.total < H 3 4 (m + 2))
    (hind : H 3 4 m ≤ (D.delPair u v huv).total)
    (hQ0 : D.x₂ u v = 0 → 10 ≤ D.x₁ u + D.x₁ v)
    (hk73 : ∀ w : Fin (m + 2), w ≠ u → w ≠ v → 9 ≤ D.x₂ u w + D.x₂ v w + D.x₂ u v) :
    1 ≤ D.x₂ u v := by
  by_contra h0
  have hx20 : D.x₂ u v = 0 := by omega
  have h10 := hQ0 hx20
  have hsum : 9 * m ≤ ∑ w ∈ (Finset.univ.erase u).erase v, (D.x₂ u w + D.x₂ v w) := by
    have hcard : ((Finset.univ.erase u).erase v).card = m := by
      have hv_mem : v ∈ Finset.univ.erase u := Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
      rw [Finset.card_erase_of_mem hv_mem, Finset.card_erase_of_mem (Finset.mem_univ u),
          Finset.card_univ, Fintype.card_fin]; omega
    calc 9 * m = ∑ _w ∈ (Finset.univ.erase u).erase v, 9 := by
          rw [Finset.sum_const, hcard]; simp [mul_comm]
      _ ≤ ∑ w ∈ (Finset.univ.erase u).erase v, (D.x₂ u w + D.x₂ v w) := by
          refine Finset.sum_le_sum (fun w hw => ?_)
          have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
          have hwu : w ≠ u := (Finset.mem_erase.mp (Finset.mem_erase.mp hw).2).1
          have := hk73 w hwu hwv; omega
  have htot := D.total_eq_delPair_add u v huv
  have hdiff := H_34_diff (m + 2) (by omega)
  simp only [Nat.add_sub_cancel] at hdiff
  omega

/-! ### 5. Corollary 6.4 (`iocr(K_{4,4,4}) >= 60`) and Asymptotic `iocr` Averaging -/

/-- **Corollary 6.4 (12-vertex counting lower bound for `K_{4,4,4}`):**
If `8 * cr >= sum_{v : Fin 12} del(v)` and every single-vertex deletion `K_{3,4,4}` has `del(v) >= 40`,
then `cr >= 60 = H(4, 4, 4)`. -/
theorem cor_6_4_k444_lower_bound (cr : ℕ) (del : Fin 12 → ℕ)
    (hcount : ∑ v : Fin 12, del v ≤ 8 * cr)
    (hk344 : ∀ v : Fin 12, 40 ≤ del v) :
    H 4 4 4 ≤ cr := by
  have hsum : 480 ≤ ∑ v : Fin 12, del v := by
    calc 480 = ∑ _v : Fin 12, 40 := by decide
      _ ≤ ∑ v : Fin 12, del v := Finset.sum_le_sum (fun v _ => hk344 v)
  have h60 : H 4 4 4 = 60 := rfl
  omega

/-- General 2-variable linear-combination averaging lemma for asymptotic `iocr(K_{n,n,n}) / A(n,n,n)`.
Given `c₁ * b + c₂ * m >= rhs` (from random induced `K_{a,b,c}` subgraphs, with `c₁ <= c₂`)
and `2 * b + m >= 12` (from `[SS] Theorem 2` on `K_{n,2n}`), yields the exact lower bound on `(b + m) / 9`. -/
theorem asymp_iocr_combine {b m c₁ c₂ rhs : ℚ}
    (h12 : c₁ ≤ c₂) (hc2 : 0 < c₂)
    (hsub : rhs ≤ c₁ * b + c₂ * m)
    (hSS : 12 ≤ 2 * b + m) :
    (rhs + 12 * (c₂ - c₁)) / (9 * (2 * c₂ - c₁)) ≤ (b + m) / 9 := by
  have hden : 0 < 2 * c₂ - c₁ := by linarith
  have hcomb : rhs + 12 * (c₂ - c₁) ≤ (2 * c₂ - c₁) * (b + m) := by nlinarith
  have hdiv : (rhs + 12 * (c₂ - c₁)) / (2 * c₂ - c₁) ≤ b + m := by
    rw [div_le_iff₀ hden]; linarith
  have heq : (rhs + 12 * (c₂ - c₁)) / (9 * (2 * c₂ - c₁)) =
      ((rhs + 12 * (c₂ - c₁)) / (2 * c₂ - c₁)) / 9 := by
    rw [div_div, mul_comm (2 * c₂ - c₁) 9]
  rw [heq]; linarith

/-- **Theorem 6.2 Asymptotic Corollary (`178/243 > 0.732510` from `K_{3,4,5} = 62`):**
From `36 b + 45 m >= 248` and `2 b + m >= 12`, proves `(b + m) / 9 >= 178 / 243 > 732510 / 1000000`. -/
theorem cor_6_2_asymp_iocr_178_243 {b m : ℚ}
    (hk345 : 248 ≤ 36 * b + 45 * m) (hSS : 12 ≤ 2 * b + m) :
    (732510 : ℚ) / 1000000 < 178 / 243 ∧ (178 : ℚ) / 243 ≤ (b + m) / 9 := by
  refine ⟨by norm_num, ?_⟩
  have h := asymp_iocr_combine (c₁ := 36) (c₂ := 45) (rhs := 248)
    (by norm_num) (by norm_num) hk345 hSS
  norm_num at h
  exact h

/-- **Next-target Asymptotic Corollary (`188/255 > 0.737254` from `K_{3,4,7} = 117`):**
From `69 b + 77 m >= 468` and `2 b + m >= 12`, proves `(b + m) / 9 >= 188 / 255`. -/
theorem asymp_iocr_k347_188_255 {b m : ℚ}
    (hk347 : 468 ≤ 69 * b + 77 * m) (hSS : 12 ≤ 2 * b + m) :
    (737254 : ℚ) / 1000000 < 188 / 255 ∧ (188 : ℚ) / 255 ≤ (b + m) / 9 := by
  refine ⟨by norm_num, ?_⟩
  have h := asymp_iocr_combine (c₁ := 69) (c₂ := 77) (rhs := 468)
    (by norm_num) (by norm_num) hk347 hSS
  norm_num at h
  exact h

/-- **Next-target Asymptotic Corollary (`478/645 > 0.741085` from `K_{3,5,5} = 92`):**
From `320 b + 375 m >= 2208` and `2 b + m >= 12`, proves `(b + m) / 9 >= 478 / 645`. -/
theorem asymp_iocr_k355_478_645 {b m : ℚ}
    (hk355 : 2208 ≤ 320 * b + 375 * m) (hSS : 12 ≤ 2 * b + m) :
    (741085 : ℚ) / 1000000 < 478 / 645 ∧ (478 : ℚ) / 645 ≤ (b + m) / 9 := by
  refine ⟨by norm_num, ?_⟩
  have h := asymp_iocr_combine (c₁ := 320) (c₂ := 375) (rhs := 2208)
    (by norm_num) (by norm_num) hk355 hSS
  norm_num at h
  exact h

/-- **Next-target Asymptotic Corollary (`136/183 > 0.743169` from `K_{4,4,5} = 92`):**
From `39 b + 50 m >= 276` and `2 b + m >= 12`, proves `(b + m) / 9 >= 136 / 183`. -/
theorem asymp_iocr_k445_136_183 {b m : ℚ}
    (hk445 : 276 ≤ 39 * b + 50 * m) (hSS : 12 ≤ 2 * b + m) :
    (743169 : ℚ) / 1000000 < 136 / 183 ∧ (136 : ℚ) / 183 ≤ (b + m) / 9 := by
  refine ⟨by norm_num, ?_⟩
  have h := asymp_iocr_combine (c₁ := 39) (c₂ := 50) (rhs := 276)
    (by norm_num) (by norm_num) hk445 hSS
  norm_num at h
  exact h

/-! ### 6. Master All-`n` Induction Schema for `K_{3,3,n}` -/

/-- Exact 4-way case split on odd `X₀` matching the four `K_{3,3,n}` orbit verifiers:
`X₀ = 1`, `X₀ = 3`, `X₀ = 5`, or `X₀ >= 7` (odd). -/
theorem odd_X0_four_cases {X₀ : ℕ} (hodd : X₀ % 2 = 1) :
    X₀ = 1 ∨ X₀ = 3 ∨ X₀ = 5 ∨ (7 ≤ X₀ ∧ X₀ % 2 = 1) := by
  omega

/-- **Master All-`n` Induction Schema for Harborth's Conjecture on `K_{3,3,n}`:**
Combines:
  - Base cases `n = 1, 2, 3`,
  - **Even-Step Inductive Closure** `P(2r - 1) ∧ P(2r - 2) -> P(2r)` (Corollary 5.23), and
  - **Odd-Step Inductive Closure** `P(2r) ∧ P(2r - 1) -> P(2r + 1)`
to conclude `P n` for **every integer `n >= 1`**. -/
theorem harborth_k33n_all_n_master (P : ℕ → Prop)
    (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (heven : ∀ r : ℕ, 2 ≤ r → P (2 * r - 1) → P (2 * r - 2) → P (2 * r))
    (hodd : ∀ r : ℕ, 2 ≤ r → P (2 * r) → P (2 * r - 1) → P (2 * r + 1)) :
    ∀ n : ℕ, 1 ≤ n → P n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    match n with
    | 0 => omega
    | 1 => exact h1
    | 2 => exact h2
    | 3 => exact h3
    | m + 4 =>
      rcases Nat.even_or_odd (m + 4) with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hr2 : 2 ≤ r := by omega
        have heq : m + 4 = 2 * r := by omega
        rw [heq]
        exact heven r hr2 (ih (2 * r - 1) (by omega) (by omega))
          (ih (2 * r - 2) (by omega) (by omega))
      · have hr2 : 2 ≤ r := by omega
        rw [hr]
        exact hodd r hr2 (ih (2 * r) (by omega) (by omega))
          (ih (2 * r - 1) (by omega) (by omega))

end Harborth.MainConjecture
