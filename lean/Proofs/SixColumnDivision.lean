import SixColumnMoments
/-! Diagonal division on a finite grid. Total degree is expressed in the dual
Vandermonde basis. This avoids a choice of interpolating polynomial. -/
namespace Harborth.SixColumn
noncomputable section
variable {K : Type} [Field K] {n : ℕ}
abbrev Sq (n : ℕ) (K : Type) := Fin n → Fin n → K

def M (u b v : Fin n → K) (p : ℕ) := ∑ i, b i * v i * u i ^ p

def MM (u b : Fin n → K) (J : Sq n K) (p q : ℕ) :=
  M u b (fun i => M u b (J i) q) p

def Low (u b : Fin n → K) (J : Sq n K) (t : ℕ) : Prop :=
  ∀ p q, p + q ≤ t → MM u b J p q = 0

variable {u b : Fin n → K} {J Q : Sq n K} {t : ℕ}

lemma M_inj (hu : Function.Injective u) (hb : ∀ i, b i ≠ 0)
    {v : Fin n → K} (h : ∀ p < n, M u b v p = 0) : ∀ i, v i = 0 := by
  have e : (fun i => b i * v i) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hu
    intro i
    exact h _ i.isLt
  intro i
  exact (mul_eq_zero.mp (congrFun e i)).resolve_left (hb i)

lemma MM_flip (u b : Fin n → K) (J : Sq n K) (p q : ℕ) :
    MM u b (Function.swap J) p q = MM u b J q p := by
  simp only [MM,M,Function.swap,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

lemma Low.right (h : Low u b J t) (hu : Function.Injective u) (hb : ∀ i, b i ≠ 0)
    {q : ℕ} (hq : n + q ≤ t+1) : ∀ i, M u b (J i) q = 0 :=
  M_inj hu hb fun p hp => h p q (by omega)

lemma Low.flip (h : Low u b J t) : Low u b (Function.swap J) t := by
  intro p q hp
  rw [MM_flip]
  exact h _ _ (by omega)

lemma Low.zero (h : Low u b J t) (hu : Function.Injective u) (hb : ∀ i, b i ≠ 0)
    (ht : 2*n ≤ t+2) : J = 0 := by
  funext i j
  exact M_inj hu hb (v := J i) (fun q hq => h.right hu hb (by omega) i) j

variable [CharP K 2]

def Divides (u : Fin n → K) (J Q : Sq n K) : Prop :=
  ∀ i j, J i j = (u i + u j) * Q i j

omit [CharP K 2] in
lemma Divides.moments (d : Divides u J Q) (b : Fin n → K) (p q : ℕ) :
    MM u b J p q = MM u b Q (p+1) q + MM u b Q p (q+1) := by
  simp only [MM,M,d _,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib,pow_succ]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

omit [CharP K 2] in
lemma Divides.low (d : Divides u J Q) (h : Low u b J t)
    (hz : ∀ i, M u b (Q i) 0 = 0) : Low u b Q (t+1) := by
  intro p q
  induction q generalizing p with
  | zero => intro _; simp only [MM,hz]; simp [M]
  | succ q ih =>
    intro hp
    have e := h p q (by omega)
    rw [d.moments,ih (p+1) (by omega),zero_add] at e
    exact e

def quotient (u b : Fin n → K) (J : Sq n K) : Sq n K :=
  fun i j => if j = i then (∑ k, b k * (J i k / (u i + u k))) / b i
    else J i j / (u i + u j)

lemma quotient_divides (hu : Function.Injective u) (b : Fin n → K)
    (hd : ∀ i, J i i = 0) : Divides u J (quotient u b J) := by
  intro i j
  by_cases h : j = i
  · subst j; rw [hd,CharTwo.add_self_eq_zero,zero_mul]
  have nz : u i + u j ≠ 0 := fun e => h (hu (CharTwo.add_eq_zero.mp e)).symm
  rw [quotient,if_neg h,mul_div_cancel₀ _ nz]

lemma quotient_low (h : Low u b J t) (hu : Function.Injective u) (hb : ∀ i, b i ≠ 0)
    (hd : ∀ i, J i i = 0) : Low u b (quotient u b J) (t+1) := by
  apply (quotient_divides hu b hd).low h
  intro i
  have e (j : Fin n) : b j * quotient u b J i j =
      (if j = i then ∑ k, b k * (J i k / (u i + u k)) else 0) +
      b j * (J i j / (u i + u j)) := by
    by_cases hji : j = i
    · subst j; simp [quotient,hd,mul_div_cancel₀ _ (hb i)]
    · simp [quotient,hji]
  simp only [M,pow_zero,mul_one,e,Finset.sum_add_distrib,Finset.sum_ite_eq',
    Finset.mem_univ,if_true,CharTwo.add_self_eq_zero]

omit [CharP K 2] in
lemma Low.unique (h : Low u b J t) (h' : Low u b Q t)
    (hu : Function.Injective u) (hb : ∀ i, b i ≠ 0)
    (ht : n ≤ t+1) (he : ∀ i j, i ≠ j → J i j = Q i j) : J = Q := by
  funext i j
  by_cases e : i = j
  · subst j
    have eq := (h.right hu hb (q := 0) (by omega) i).trans
      (h'.right hu hb (q := 0) (by omega) i).symm
    simp only [M,pow_zero,mul_one,← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at eq
    have hsum : ∑ j ∈ Finset.univ.erase i, b j * J i j =
        ∑ j ∈ Finset.univ.erase i, b j * Q i j :=
      Finset.sum_congr rfl fun j hj => by rw [he i j (Finset.mem_erase.mp hj).1.symm]
    rw [hsum] at eq
    exact mul_left_cancel₀ (hb _) (add_right_cancel eq)
  exact he i j e

lemma quotient_flip (h : Low u b J t) (hu : Function.Injective u) (hb : ∀ i, b i ≠ 0)
    (ht : n ≤ t + 2) (hd : ∀ i, J i i = 0) :
    quotient u b (Function.swap J) = Function.swap (quotient u b J) := by
  apply (quotient_low h.flip hu hb hd).unique (quotient_low h hu hb hd).flip hu hb ht
  intro i j ne
  simp [quotient,ne,Ne.symm ne,add_comm]

omit [CharP K 2] in
lemma quotient_M {m : ℕ} {s c : Fin m → K} {T : Fin m → Sq n K}
    {p : ℕ} (h : ∀ i j, M s c (fun r => T r i j) p = 0) (u b : Fin n → K) (i j : Fin n) :
    M s c (fun r => quotient u b (T r) i j) p = 0 := by
  by_cases e : j = i
  · subst j
    simp only [M,quotient,if_true,div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro k _
    convert congrArg (fun x => b k * x * (u i + u k)⁻¹ * (b i)⁻¹) (h i k) using 1
    · simp only [M,Finset.mul_sum,Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · simp
  · simp only [M,quotient,if_neg e]
    convert congrArg (fun x => x / (u i + u j)) (h i j) using 1
    · simp only [M,div_eq_mul_inv,Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    · simp
end
end Harborth.SixColumn
