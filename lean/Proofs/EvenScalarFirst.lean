import EvenScalarTier
namespace Harborth.EvenScalar.Grid
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d : ℕ}
variable (G : Grid K (2*a) (2*d)) (φ : Mask K (2*a) (2*d))

structure FirstData (J F : Coeff K) (P : ℕ → Tri K) (Z : ℕ → ℕ → ℕ → K) : Prop where
  supp : Supported a d J
  st : StageA a d F Z
  tiers : Tiers a d F
  horizontal : ∀ p ≤ d, ∀ q ≤ d, ∀ k ≤ a-3, ∀ l,
    F p q k l = G.mom φ (P p) q k l
  below : ∀ p < d-2, P p = 0
  low : P (d-2) = part a d J (d+1)
  high : P (d-1) = fun x v y => part a d J d x v y + G.τ * part a d J (d+1) x v y

variable {G φ} {J F : Coeff K} {P : ℕ → Tri K} {Z : ℕ → ℕ → ℕ → K}
variable (T : G.FirstData φ J F P Z)

include T in
theorem FirstData.D (ha : 3 ≤ a)
    (p q k l : ℕ) (hp : p ≤ d) (hq : q < p) (hk : k ≤ a-3)
    (hl : l ≤ a+2) (hpl : p+l ≤ a+d) (sum : k+l < 2*a) :
    Z p q (k+l) = G.mom φ (P p) q k l + G.mom φ (P q) p k l := by
  rw [extend_A T.st T.tiers ha p q k l hp hq hk hl hpl sum,
    T.horizontal p hp q (by omega) k hk l,T.horizontal q (by omega) p hp k hk l]

include T in
theorem FirstData.below_zero (ha : 3 ≤ a) {p q n : ℕ}
    (hp : p < d-2) (hq : q < p) (hn : n < 2*a) : Z p q n = 0 := by
  rw [show n = min n (a-3)+(n-(a-3)) by omega,
    T.D ha p q _ _ (by omega) hq (by omega) (by omega) (by omega) (by omega),
    T.below p hp,T.below q (by omega)]
  simp [mom,H]

include T in
theorem FirstData.flatten (ha : 3 ≤ a) (hd : 3 ≤ d)
    {p q e h : ℕ} (hp : d-2 ≤ p) (hq : q < p) (nz : A J p q e h ≠ 0) :
    Z p q (e+h+1) = G.mom φ (P p) q (min e (a-3)) (h+(e-(a-3))+1) +
      G.mom φ (P q) p (min e (a-3)) (h+(e-(a-3))+1) := by
  rw [show e+h+1 = min e (a-3)+(h+(e-(a-3))+1) by omega]
  rcases (show p = d-2 ∨ p = d-1 ∨ d ≤ p by omega) with eq|eq|top
  · subst p
    have := A_low T.supp hd nz
    apply T.D ha <;> omega
  · subst p
    have := A_high T.supp hd nz
    apply T.D ha <;> omega
  · have := A_top T.supp top nz
    apply T.D ha <;> omega

variable (G φ)
/-- Formula (B) after removal of the terms p < d-2 by below_zero. -/
def firstS (a d : ℕ) (J : Coeff K) (Z : ℕ → ℕ → ℕ → K) :=
  ∑ p : Fin (d+2), ∑ q : Fin (d+2), ∑ e : Fin (a+2), ∑ h : Fin (a+2),
    if q.val < p.val ∧ d-2 ≤ p.val then A J p q e h * Z p q (e.val+h.val+1) else 0
def firstW (J : Coeff K) (P : ℕ → Tri K) :=
  ∑ p : Fin (d+2), ∑ q : Fin (d+2), ∑ e : Fin (a+2), ∑ h : Fin (a+2),
    A J p q e h * G.mom φ (P p) q e (h.val+1)

def flatMom (P : ℕ → Tri K) (p q e h : ℕ) :=
  G.mom φ (P p) q (min e (a-3)) (h+(e-(a-3))+1)

variable {G φ}
include T in
theorem FirstData.swap (ha : 3 ≤ a) (hd : 3 ≤ d) :
    firstS a d J Z = ∑ p : Fin (d+2), ∑ q : Fin (d+2),
      ∑ e : Fin (a+2), ∑ h : Fin (a+2), corr J p q e h * G.flatMom φ P p q e h := by
  have sep (p q e h : ℕ) : corr J p q e h * G.flatMom φ P p q e h =
      (if q < p then A J p q e h * G.flatMom φ P p q e h else 0) +
      (if p < q then A J q p e h * G.flatMom φ P p q e h else 0) := by
    unfold corr
    split_ifs <;> first | omega | simp
  simp only [sep,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun p q : Fin (d+2) => ∑ e : Fin (a+2), ∑ h : Fin (a+2),
    if p.val < q.val then A J q p e h * G.flatMom φ P p q e h else 0)]
  simp only [← Finset.sum_add_distrib]
  unfold firstS
  repeat' first | apply Finset.sum_congr rfl; intro _ _
  rename_i p _ q _ e _ h _
  by_cases lt : q.val < p.val
  · simp only [lt,true_and,if_true]
    by_cases low : d-2 ≤ p.val
    · rw [if_pos low]
      by_cases z : A J p q e h = 0
      · simp [z]
      rw [T.flatten ha hd low lt z,mul_add]; rfl
    simp [low,flatMom,T.below p (by omega),T.below q (by omega),mom,H]
  simp [lt]

end
end Harborth.EvenScalar.Grid
