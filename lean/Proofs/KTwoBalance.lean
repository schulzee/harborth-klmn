import KTwoDefs

/-! K2mn Lemmas 3.2 and 3.3: the four full-grid sums vanish before removing
the phantom cells. The proof does not need characteristic two. -/
namespace Harborth.Two
open Polynomial Harborth.Paper1
noncomputable section
variable {K : Type} [Field K] {m n : ℕ} {p q : T K n}

def xPoly (p : T K n) (u y v : K) : K[X] :=
  ∑ i, ∑ j, (p i j).eval (C y) * C (u ^ (i : ℕ) * v ^ (j : ℕ))

def yPoly (p : T K n) (x u v : K) : K[X] :=
  ∑ i, ∑ j, (p i j).map (evalRingHom x) * C (u ^ (i : ℕ) * v ^ (j : ℕ))

lemma xPoly_eval (p : T K n) (x u y v : K) :
    (xPoly p u y v).eval x = value p x u y v := by
  simp only [xPoly, value, atXY, evalBiv, eval_finsetSum, eval_mul, eval_C, mul_assoc]

lemma yPoly_eval (p : T K n) (x u y v : K) :
    (yPoly p x u v).eval y = value p x u y v := by
  have eq (f : K[X][X]) : (f.map (evalRingHom x)).eval y = (f.eval (C y)).eval x := by
    simpa using (eval_map_apply (p := f) (evalRingHom x) (C y))
  simp only [yPoly, value, atXY, evalBiv, eval_finsetSum, eval_mul, eval_C, eq, mul_assoc]

lemma xPoly_bound (h : Bounded m p) (u y v : K) :
    (xPoly p u y v).natDegree ≤ m/2 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_mul_C_le _ _).trans ((h i j).left y)

lemma yPoly_bound (h : Bounded m p) (x u v : K) :
    (yPoly p x u v).natDegree ≤ (m-1)/2 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_mul_C_le _ _).trans ((h i j).right x)

private theorem balanceSum {d : ℕ} {w : Row d → K} (hw : Function.Injective w)
    (P Q : K[X]) (c : K) {F : Row d → K} (deg : P.natDegree + Q.natDegree ≤ d)
    (eq : ∀ i, F i = c * (lagrangeWeight w i * (P.eval (w i) * Q.eval (w i)))) :
    ∑ i, F i = 0 := by
  have cap : (P*Q).natDegree ≤ d+2-2 := (natDegree_mul_le.trans deg)
  have sum := sum_lagrange_eq_zero hw (by omega) cap
  simp only [eq, ← eval_mul, ← Finset.mul_sum, sum, mul_zero]

private lemma degreeExtra {d : ℕ} (hd : 0 < d) {P Q : K[X]}
    (hP : P.natDegree ≤ d/2) (hQ : Q.natDegree ≤ (d-1)/2) (z : K) :
    ((X-C z)*P).natDegree + Q.natDegree ≤ d := by
  have t := natDegree_mul_le (p := X-C z) (q := P)
  rw [natDegree_X_sub_C] at t
  omega

theorem kernel_balanced (L : Labels K m n) (hm : 0 < m) (hn : 0 < n)
    (hp : Bounded m p) (hq : Bounded m q) : Balanced L (kernel L p q) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i f
    apply balanceSum L.hw
      ((X-C (L.w f.2)) * sliceX (atXY p (L.x i) (L.x f.1)) (L.w f.2))
      (sliceY (atXY q (L.x f.1) (L.x i)) (L.w f.2))
      (lagrangeWeight L.x i * wt L f * (L.x i - L.x f.1))
      (degreeExtra hn (sliceX_natDegree_le _ _) (sliceY_natDegree_le _ _) _)
    intro j
    simp only [kernel, wt, sample, value, eval_mul, eval_sub, eval_X, eval_C,
      sliceX_eval, sliceY_eval]
    ring
  · intro j f
    apply balanceSum L.hx
      ((X-C (L.x f.1)) * xPoly p (L.w j) (L.x f.1) (L.w f.2))
      (yPoly q (L.x f.1) (L.w f.2) (L.w j))
      (lagrangeWeight L.w j * wt L f * (L.w j - L.w f.2))
      (degreeExtra hm (xPoly_bound hp _ _ _) (yPoly_bound hq _ _ _) _)
    intro i
    simp only [kernel, wt, sample, eval_mul, eval_sub, eval_X, eval_C,
      xPoly_eval, yPoly_eval]
    ring
  · intro i e
    apply balanceSum L.hw
      ((X-C (L.w e.2)) * sliceX (atXY q (L.x i) (L.x e.1)) (L.w e.2))
      (sliceY (atXY p (L.x e.1) (L.x i)) (L.w e.2))
      (lagrangeWeight L.x i * wt L e * (L.x i - L.x e.1))
      (degreeExtra hn (sliceX_natDegree_le _ _) (sliceY_natDegree_le _ _) _)
    intro j
    simp only [kernel, wt, sample, value, eval_mul, eval_sub, eval_X, eval_C,
      sliceX_eval, sliceY_eval]
    ring
  · intro j e
    apply balanceSum L.hx
      ((X-C (L.x e.1)) * xPoly q (L.w j) (L.x e.1) (L.w e.2))
      (yPoly p (L.x e.1) (L.w e.2) (L.w j))
      (lagrangeWeight L.w j * wt L e * (L.w j - L.w e.2))
      (degreeExtra hm (xPoly_bound hq _ _ _) (yPoly_bound hp _ _ _) _)
    intro i
    simp only [kernel, wt, sample, eval_mul, eval_sub, eval_X, eval_C,
      xPoly_eval, yPoly_eval]
    ring

theorem testK_balanced (L : Labels K m n) (hm : 0 < m) (hn : 0 < n)
    (hp : Bounded m p) {l r : K[X]} (hl : l.natDegree ≤ (m-1)/2+1)
    (hr : r.natDegree ≤ m/2+1) (g : BivPoly K (n/2) ((n-1)/2)) :
    Balanced L (testK L p l r g) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i f
    apply balanceSum L.hw
      ((X-C (L.w f.2)) * sliceX (atXY p (L.x i) (L.x f.1)) (L.w f.2))
      (sliceY g (L.w f.2))
      (lagrangeWeight L.x i * wt L f * l.eval (L.x i) * r.eval (L.x f.1))
      (degreeExtra hn (sliceX_natDegree_le _ _) (sliceY_natDegree_le _ _) _)
    intro j
    simp only [testK, wt, sample, value, eval_mul, eval_sub, eval_X, eval_C,
      sliceX_eval, sliceY_eval]
    ring
  · intro j f
    apply balanceSum L.hx
      (xPoly p (L.w j) (L.x f.1) (L.w f.2)) l
      (lagrangeWeight L.w j * wt L f * (L.w j - L.w f.2) *
        r.eval (L.x f.1) * evalBiv g (L.w f.2) (L.w j))
      ((Nat.add_le_add (xPoly_bound hp _ _ _) hl).trans (by omega))
    intro i
    simp only [testK, wt, sample, xPoly_eval]
    ring
  · intro i e
    apply balanceSum L.hw
      ((X-C (L.w e.2)) * sliceX g (L.w e.2))
      (sliceY (atXY p (L.x e.1) (L.x i)) (L.w e.2))
      (lagrangeWeight L.x i * wt L e * l.eval (L.x e.1) * (-r.eval (L.x i)))
      (degreeExtra hn (sliceX_natDegree_le _ _) (sliceY_natDegree_le _ _) _)
    intro j
    simp only [testK, wt, sample, value, eval_mul, eval_sub, eval_X, eval_C,
      sliceX_eval, sliceY_eval]
    ring
  · intro j e
    apply balanceSum L.hx
      (yPoly p (L.x e.1) (L.w e.2) (L.w j)) r
      (lagrangeWeight L.w j * wt L e * (L.w e.2 - L.w j) *
        l.eval (L.x e.1) * evalBiv g (L.w j) (L.w e.2))
      ((Nat.add_le_add (yPoly_bound hp _ _ _) hr).trans (by omega))
    intro i
    simp only [testK, wt, sample, yPoly_eval]
    ring

#print axioms kernel_balanced
#print axioms testK_balanced
end
end Harborth.Two
