import Orders

/- K567mn v1.1.0, §3. We write D in the order K[r][z], z = Y or X.
   Use differences throughout; in characteristic two these equal the sums. -/
namespace Harborth.Family
open Polynomial

variable {K : Type} [Field K] {a b d e : ℕ}

noncomputable def nodePoly (x : Fin a → K) : K[X] := ∏ i, (X - C (x i))

lemma nodeDegree (x : Fin a → K) : (nodePoly x).natDegree = a := by
  unfold nodePoly
  rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
  simp

lemma node_ne (x : Fin a → K) : nodePoly x ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _ _ => X_sub_C_ne_zero _

lemma node_eval_ne (x : Fin a → K) {z : K} (h : ∀ i, z ≠ x i) :
    (nodePoly x).eval z ≠ 0 := by
  rw [nodePoly, eval_prod]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => by simpa using sub_ne_zero.mpr (h i)

def cap (p : K[X][X]) (r z : ℕ) : Prop :=
  (∀ i, (p.coeff i).natDegree ≤ r) ∧ p.natDegree ≤ z

/-- Incidence after the independent variable of cap zero has been removed.
    x are the nodes furnishing the common factor, y the diagonal tests. -/
structure Incidence (x : Fin a → K) (y : Fin b → K) (p : K[X][X]) : Prop where
  hx : Function.Injective x
  hy : Function.Injective y
  apart : ∀ i j, y j ≠ x i
  grid : ∀ i j, (p.map (evalRingHom (x i))).eval (y j) = 0
  diag : ∀ j, (p.map (evalRingHom (y j))).eval (y j) = 0

theorem common {x : Fin a → K} {y : Fin b → K} {p : K[X][X]}
    (h : Incidence x y p) (hz : p.natDegree < b) : C (nodePoly x) ∣ p := by
  rw [C_dvd_iff_dvd_coeff]
  intro k
  unfold nodePoly
  apply Finset.prod_dvd_of_coprime ((pairwise_coprime_X_sub_C h.hx).set_pairwise _)
  intro i _
  have step : p.map (evalRingHom (x i)) = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ h.hy (h.grid i)
    simpa using lt_of_le_of_lt (natDegree_map_le (p := p) (f := evalRingHom (x i))) hz
  have val := congrArg (fun q : K[X] => q.coeff k) step
  simp only [coeff_map, coeff_zero] at val
  exact dvd_iff_isRoot.mpr val

lemma diagCap {p : K[X][X]} (hp : cap p d e) : (p.eval X).natDegree ≤ d + e := by
  rw [eval_eq_sum_range]
  apply natDegree_sum_le_of_forall_le
  intro i hi
  have le : i ≤ e := le_trans (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hp.2
  exact natDegree_mul_le.trans (Nat.add_le_add (hp.1 i) (by simpa using le))

lemma unshift {p : K[X][X]} (hp : ∀ i, (((X - C X) * p).coeff i).natDegree ≤ d) :
    ∀ i, p.coeff i ≠ 0 → (p.coeff i).natDegree + 1 ≤ d := by
  intro i
  induction i with
  | zero =>
    intro ne
    have h := hp 0
    rw [sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul, zero_sub,
      natDegree_neg, natDegree_X_mul ne] at h
    exact h
  | succ i ih =>
    intro ne
    have h := hp (i+1)
    rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul] at h
    have bound : (p.coeff i).natDegree ≤ d := by
      by_cases hi : p.coeff i = 0
      · simp [hi]
      · exact (Nat.le_succ _).trans (ih hi)
    by_contra bad
    rw [natDegree_sub_eq_right_of_natDegree_lt (by rw [natDegree_X_mul ne]; omega),
      natDegree_X_mul ne] at h
    omega

/-- Extract both factors and the exact quotient caps. Use D's r-cap a+d.
    The strict positivity of d and e is part of the conclusion: a zero
    cap for either quotient variable rules out the initial nonzero D. -/
theorem factor {x : Fin a → K} {y : Fin b → K} {p : K[X][X]}
    (h : Incidence x y p) (nz : p ≠ 0) (degree : cap p (a+d) e) (room : d+e < b) :
    0 < d ∧ 0 < e ∧ ∃ f : K[X][X], f ≠ 0 ∧
      p = C (nodePoly x) * ((X - C X) * f) ∧ cap f (d-1) (e-1) := by
  obtain ⟨q,hq⟩ := common h (by have := degree.2; omega)
  have hq0 : q ≠ 0 := by intro h0; simp [hq,h0] at nz
  have cq : cap q d e := by
    constructor
    · intro i
      by_cases ne : q.coeff i = 0
      · simp [ne]
      have hi := degree.1 i
      rw [hq, coeff_C_mul, natDegree_mul (node_ne x) ne, nodeDegree] at hi
      omega
    · have hi := degree.2
      rw [hq,natDegree_C_mul (node_ne x)] at hi
      exact hi
  have val : q.eval X = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ h.hy
    · intro j
      have v := h.diag j
      rw [hq, Polynomial.map_mul, map_C, eval_mul, eval_C] at v
      have z : (evalRingHom (y j)) (nodePoly x) ≠ 0 := node_eval_ne x (fun i => h.apart i j)
      have ev := (mul_eq_zero.mp v).resolve_left z
      have eq := eval_map_apply (p := q) (evalRingHom (y j)) X
      rw [show evalRingHom (y j) X = y j from eval_X] at eq
      exact eq.symm.trans ev
    · simpa using lt_of_le_of_lt (diagCap cq) room
  obtain ⟨f,hf⟩ := dvd_iff_isRoot.mpr (show q.IsRoot X from val)
  have nf : f ≠ 0 := by intro h0; simp [hf,h0] at hq0
  have cz := cq.2
  rw [hf, natDegree_mul (X_sub_C_ne_zero _) nf, natDegree_X_sub_C] at cz
  have cr := cq.1
  rw [hf] at cr
  have leading := unshift cr f.natDegree (leadingCoeff_ne_zero.mpr nf)
  refine ⟨by omega, by omega, f, nf, by rw [hq,hf], ?_, by omega⟩
  intro i
  by_cases hi : f.coeff i = 0
  · simp [hi]
  · have := unshift cr i hi
    omega

#print axioms factor
end Harborth.Family
