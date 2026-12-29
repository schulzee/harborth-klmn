import EvenScalarQuotient
namespace Harborth.EvenScalar.Grid
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d i : ℕ} {J F : Coeff K}
variable (G : Grid K (2*a) (2*d)) (φ : Mask K (2*a) (2*d))

structure LateData (i : ℕ) (J F : Coeff K) (P : ℕ → Tri K) (Z : ℕ → ℕ → ℕ → K) : Prop where
  pos : 0 < i
  caps : StageCaps a d i J
  st : StageA a d F Z
  horizontal : ∀ p ≤ d, ∀ q ≤ d, ∀ k, k+3 ≤ a+i → ∀ l,
    F p q k l = G.mom φ (P p) q k l
  below : ∀ p < d-2, P p = 0
  ext : G.Extended φ (P (d-2))
  alt : Alternating a J (d-2)

/-- A moment at a fixed split of n. Only the strip p = d-2 requires
a change of row exponents in positive stages. -/
def fixedMom (P : ℕ → Tri K) (q n : ℕ) :=
  G.mom φ (P (d-2)) q (n-(a+2)) (min n (a+2))

variable {G φ} {P : ℕ → Tri K} {Z : ℕ → ℕ → ℕ → K}
variable (T : G.LateData φ i J F P Z)

include T in
omit [CharP K 2] in
theorem LateData.low_z (ha : 3 ≤ a) {p q n : ℕ} (lt : q < p) (lo : p < d-2)
    (hn : n+i < 2*a) : Z p q n = 0 := by
  have := T.pos
  rw [show n = n-a+min n a by omega,T.st p (by omega) q (by omega) _ (by omega)
    _ (by omega) (by omega),T.horizontal p (by omega) q (by omega) _ (by omega),
    T.horizontal q (by omega) p (by omega) _ (by omega),T.below p lo,T.below q (by omega)]
  simp [mom,H]

include T in
theorem LateData.at_low (ha : 3 ≤ a) (_hd : 3 ≤ d) {q e h : ℕ} (lt : q < d-2)
    (nz : Q d J (d-2) q e h ≠ 0) :
    Z (d-2) q (e+h+1) = G.mom φ (P (d-2)) q e (h+1) := by
  have := T.pos
  have cap := Q_caps T.caps nz
  let n := e+h+1
  have le : n-a+3 ≤ a+i := by dsimp [n]; omega
  rw [show e+h+1 = n-a+min n a by dsimp [n]; omega,T.st _ (by omega) q (by omega)
    _ (by omega) _ (by omega) (by dsimp [n]; omega),
    T.horizontal _ (by omega) _ (by omega) _ le,T.horizontal _ (by omega) _ (by omega) _ le,
    T.below q lt,G.move φ T.ext q (by omega) _ _ (by omega) (by omega),
    G.move φ T.ext q (by omega) e (h+1) (by omega) (by omega),
    show n-a+min n a = e+(h+1) by dsimp [n]; omega]
  simp [mom,H]

include T in
omit [CharP K 2] in
theorem LateData.at_high (hd : 3 ≤ d) {p q e h : ℕ} (hi : d-1 ≤ p)
    (nz : Q d J p q e h ≠ 0) :
    Z p q (e+h+1) = G.mom φ (P p) q e (h+1) + G.mom φ (P q) p e (h+1) := by
  have := T.pos
  have cap := Q_caps T.caps nz
  rw [Nat.add_assoc e,T.st _ (by omega) _ (by omega) _ (by omega) _ (by omega) (by omega),
    T.horizontal _ (by omega) _ (by omega) _ (by omega),
    T.horizontal _ (by omega) _ (by omega) _ (by omega)]

def extra (P : ℕ → Tri K) (J : Coeff K) (p q e h : ℕ)
    (G : Grid K (2*a) (2*d)) (φ : Mask K (2*a) (2*d)) : K :=
  if p = d-2 ∧ d-2 ≤ q then Q d J p q e h * G.fixedMom φ P q (e+h+1)
  else if q = d-2 ∧ d-2 < p then Q d J p q e h * G.fixedMom φ P p (e+h+1)
  else 0

include T in
theorem LateData.compare (ha : 3 ≤ a) (hd : 3 ≤ d) (p q e h : ℕ) :
    (if q < p then Q d J p q e h * Z p q (e+h+1) else 0) +
      Q d J p q e h * G.mom φ (P p) q e (h+1) = extra P J p q e h G φ := by
  unfold extra
  by_cases z : Q d J p q e h = 0
  · simp [z]
  have cap := Q_caps T.caps z
  have := T.pos
  rcases lt_trichotomy p (d-2) with lo | eq | hi
  · rw [T.below p lo]
    split
    next lt => simp [T.low_z ha lt lo (by omega : e+h+1+i < 2*a),mom,H,
      lo.ne,show ¬ d-2 < p by omega]
    simp [mom,H,lo.ne,show ¬ d-2 < p by omega]
  · subst p
    by_cases lt : q < d-2
    · rw [if_pos lt,T.at_low ha hd lt z,CharTwo.add_self_eq_zero,
        if_neg (by omega),if_neg (by omega)]
    rw [if_neg lt,zero_add,if_pos (by omega),fixedMom,
      G.move φ T.ext q (by omega) e (h+1) (by omega) (by omega),Nat.add_assoc e]
  rw [if_pos (by omega),T.at_high hd (by omega) z,mul_add,add_right_comm,
    CharTwo.add_self_eq_zero,zero_add,if_neg (by omega)]
  by_cases eq : q = d-2
  · subst q
    rw [if_pos (by omega),fixedMom,
      G.move φ T.ext p (by omega) e (h+1) (by omega) (by omega),Nat.add_assoc e]
  rw [if_neg (by omega),T.below q (by omega)]
  simp [mom,H]

#print axioms LateData.compare
end
end Harborth.EvenScalar.Grid
