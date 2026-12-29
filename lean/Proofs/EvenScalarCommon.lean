import EvenScalar
namespace Harborth.EvenScalar.Grid
open Harborth.Paper1
noncomputable section
variable {K : Type} [Field K] {a d : ℕ}
variable (G : Grid K (2*a) (2*d)) (φ : Mask K (2*a) (2*d))

abbrev Rows (K : Type) (a : ℕ) := Fin (2*a) → ℕ → ℕ → K
abbrev Comparisons (K : Type) (a d : ℕ) := Fin (2*a) → Fin (2*d) → Fin (2*d) → K

def rowQ (d : ℕ) (B : Rows K a) (r : Fin (2*a)) (p : ℕ) (v : K) :=
  ∑ q : Fin d, B r p q * v^q.val

def rowK (d : ℕ) (B : Rows K a) (r : Fin (2*a)) (u v : K) :=
  (u+v)^2 * ∑ p : Fin d, u^p.val * rowQ d B r p v

def rowTest (R : Comparisons K a d) (B : Rows K a) (r : Fin (2*a)) (p q : ℕ) :=
  ∑ i, ∑ j, if i = j then 0 else
    lagrangeWeight G.u i * lagrangeWeight G.u j * R r i j *
      (G.u i^p * G.u j^q * rowK d B r (G.u i) (G.u j))

def rowZ (R : Comparisons K a d) (B : Rows K a) (p q n : ℕ) :=
  ∑ r, (lagrangeWeight G.s r ^ 2 * G.rowTest R B r p q) * G.s r ^ n

def rowP (J : Coeff K) (p : ℕ) : Tri K :=
  if p < d-2 then 0 else if p = d-2 then part a d J (d+1)
  else fun x v y => part a d J d x v y + G.τ * part a d J (d+1) x v y

structure RowSupport (d : ℕ) (B : Rows K a) : Prop where
  symm : ∀ r p q, B r p q = B r q p
  cap : ∀ r p q, B r p q ≠ 0 → p < d ∧ q < d ∧ p+q+4 ≤ 2*d

/-- Common-row divisibility by z² from #202. The coefficient equation is
in u, with v left as an indeterminate, evaluated at every field value. -/
structure Common (R : Comparisons K a d) (J : Coeff K) (Z : ℕ → ℕ → ℕ → K)
    (B : Rows K a) : Prop extends RowSupport d B where
  factor : ∀ r p v, part a d J (p+2) (G.s r) v (G.s r) =
    rowQ d B r p v + v^2 * rowQ d B r (p+2) v
  moments : Z = G.rowZ R B

/-- The actual four groups of equations in Theorem 2. The entries of J
other than those in the two upper strips do not enter these equations. -/
structure Equations (R : Comparisons K a d) (J : Coeff K) (B : Rows K a)
    : Prop extends RowSupport d B where
  D : ∀ r v, rowQ d B r (d-2) v = part a d J d (G.s r) v (G.s r)
  U : ∀ r v, rowQ d B r (d-1) v = part a d J (d+1) (G.s r) v (G.s r)
  low : ∀ p < d-2, ∀ q < p, ∀ r, G.rowTest R B r p q = 0
  brackets : G.Brackets φ J
  high : ∀ p, d-2 ≤ p → p < d → ∀ q < p, ∀ n, n+p+2 < 2*a+d →
    G.rowZ R B p q n =
      G.mom φ (G.rowP J p) q (min n (a-3)) (n-(a-3)) +
      G.mom φ (G.rowP J q) p (min n (a-3)) (n-(a-3))

variable {G φ} {B : Rows K a} {R : Comparisons K a d} {J : Coeff K} [CharP K 2]
theorem Candidate.equations (C : G.Candidate φ J) (ha : 3 ≤ a) (hd : 3 ≤ d)
    (c : G.Common R J (C.R.Z 0 0) B) : G.Equations φ R J B := by
  have z (r : Fin (2*a)) (p : ℕ) (hp : d ≤ p) (v : K) : rowQ d B r p v = 0 := by
    apply Finset.sum_eq_zero
    intro q _
    have w : B r p q = 0 := by by_contra nz; have := c.cap _ _ _ nz; omega
    rw [w,zero_mul]
  have T := C.laws.zero
  rw [C.start] at T
  refine ⟨c.toRowSupport,?_,?_,?_,T.brackets hd C.keys C.proj,?_⟩
  · intro r v
    have h := c.factor r (d-2) v
    rw [show d-2+2 = d by omega,z _ _ le_rfl,mul_zero,add_zero] at h
    exact h.symm
  · intro r v
    have h := c.factor r (d-1) v
    rw [show d-1+2 = d+1 by omega,z _ (d+1) (by omega),mul_zero,add_zero] at h
    exact h.symm
  · intro p hp q hq r
    have zero := sparse G.hs (fun i => lagrangeWeight G.s i ^ 2 * G.rowTest R B i p q)
      Finset.univ (by simp) (B := 2*a) (by simp)
      (fun n hn => show G.rowZ R B p q n = 0 from c.moments ▸ T.below_zero ha hp hq hn) r
    exact (mul_eq_zero.mp zero).resolve_left (pow_ne_zero _ (lagrangeWeight_ne_zero G.hs r))
  intro p lo hi q hq n hn
  have eq (r : ℕ) (lt : r < d) : G.rowP J r = C.R.P 0 0 r := by
    unfold rowP
    split
    next t => exact (T.below _ t).symm
    split
    next t => subst r; exact T.low.symm
    rw [show r = d-1 by omega,T.high]
  rw [← c.moments,eq p hi,eq q (by omega)]
  have h := T.D ha p q (min n (a-3)) (n-(a-3)) (by omega) hq
    (by omega) (by omega) (by omega) (by omega)
  rw [show min n (a-3)+(n-(a-3)) = n by omega] at h
  exact h


theorem Family.common_rows [Infinite K] (ha : 3 ≤ a) (hd : 3 ≤ d)
    (ind : G.Independent) (bin : Binary φ) {n : ℕ} (T : G.Family φ n)
    (rows : ∀ J, ∀ h : J ∈ T.W, ∃ B, G.Common R J ((T.candidate J h).R.Z 0 0) B)
    (inj : ∀ J B, Supported a d J → G.Equations φ R J B →
      part a d J d = 0 ∧ part a d J (d+1) = 0) : n = 0 := by
  let V := T.translated ha hd ind bin
  have e : V.W = ⊥ := eq_bot_iff.mpr (by
    intro J h
    obtain ⟨B,c⟩ := rows J h
    obtain ⟨z,y⟩ := inj J B (V.support J h) ((T.candidate J h).equations ha hd c)
    exact V.detect J h (G.X_no_strips φ J z y))
  have l := V.dimension
  rw [e] at l
  simpa using l

#print axioms Candidate.equations
#print axioms Family.common_rows
end
end Harborth.EvenScalar.Grid
