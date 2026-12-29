import Bridge26

/-! K26n/K24n §3, soundness of the real-valued Bernstein certificate test.
The certificate inputs correspond to scaled entries after division by the
common positive denominator. No particular certificate is assumed globally. -/
namespace Harborth.Bridge26
noncomputable section

def Q (E F W t : ℝ) := t*F + E/t - W

/-- Only the interval 1/2 ≤ t ≤ 1 needs certificates. The outer regions
    follow respectively from the semicircle and Huang–Zhao bounds. -/
theorem stability {E F W : ℝ} (hE : 0 ≤ E) (hF : 0 ≤ F) (low : W ≤ 4*E)
    (high : W ≤ 2*F) (mid : ∀ t : ℝ, 1/2 ≤ t → t ≤ 1 → 0 ≤ Q E F W t) :
    W ≤ 2 * Real.sqrt (E*F) := by
  rw [Real.sqrt_mul hE]
  let e := Real.sqrt E
  let f := Real.sqrt F
  have he : 0 ≤ e := Real.sqrt_nonneg _
  have hf : 0 ≤ f := Real.sqrt_nonneg _
  have ee : e^2 = E := Real.sq_sqrt hE
  have ff : f^2 = F := Real.sq_sqrt hF
  change W ≤ 2 * (e*f)
  by_cases left : 2 * e ≤ f
  · nlinarith [mul_nonneg he (sub_nonneg.mpr left)]
  by_cases right : f ≤ e
  · nlinarith [mul_nonneg hf (sub_nonneg.mpr right)]
  have epos : 0 < e := by linarith
  have fpos : 0 < f := by linarith
  have m := mid (e/f) (by rw [le_div_iff₀ fpos]; linarith)
    (by rw [div_le_iff₀ fpos]; linarith)
  have eq : Q E F W (e/f) = 2 * (e*f) - W := by
    unfold Q
    rw [← ee,← ff]
    field_simp
    ring
  linarith

theorem clones {E F W : ℝ} (hE : 0 ≤ E) (hF : 0 ≤ F)
    (h : W ≤ 2 * Real.sqrt (E*F)) (r : ℝ) (hr : 0 ≤ r) :
    0 ≤ (r * Real.sqrt E - Real.sqrt F)^2 ∧
    (r * Real.sqrt E - Real.sqrt F)^2 ≤ r^2*E + F - r*W := by
  rw [Real.sqrt_mul hE] at h
  refine ⟨sq_nonneg _,?_⟩
  rw [sub_sq,mul_pow,Real.sq_sqrt hE, Real.sq_sqrt hF]
  linarith [mul_le_mul_of_nonneg_left h hr]

/-- The final positive-k branch: complete the square after multiplying by 4Xt. -/
theorem positive_branch {E F W t X h k B : ℝ}
    (ht : 0 < t) (hx : 0 < X) (dom : k ≤ h)
    (base : X/t - k + B/2 ≤ Q E F W t)
    (cert : t*h^2/(2*X) ≤ B) : 0 ≤ Q E F W t := by
  have sq : 0 ≤ X/t - h + (t*h^2/(2*X))/2 := by
    have eq : X/t - h + (t*h^2/(2*X))/2 = (2*X - t*h)^2/(4*X*t) := by
      field_simp
      ring
    rw [eq]
    positivity
  linarith

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def lin (x f : ι → ℝ) := ∑ i, x i * f i
def quad (x : ι → ℝ) (M : ι → ι → ℝ) := ∑ i, ∑ j, x i * x j * M i j
def gram (L : ι → κ → ℝ) (i j : ι) := ∑ k, L i k * L j k

theorem gram_nonnegative (x : ι → ℝ) (L : ι → κ → ℝ) : 0 ≤ quad x (gram L) := by
  have eq : quad x (gram L) = ∑ k, (∑ i, x i * L i k)^2 := by
    unfold quad gram
    simp_rw [Finset.mul_sum]
    conv_lhs =>
      arg 2; ext i
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [pow_two,Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [eq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

def blend (t x y : ℝ) := (1-t)*x + t*y
def bern (t x y z : ℝ) := (1-t)^2*x + 2*t*(1-t)*y + t^2*z

theorem bern_mono {t x y z X Y Z : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (h₀ : x ≤ X) (h₁ : y ≤ Y) (h₂ : z ≤ Z) : bern t x y z ≤ bern t X Y Z := by
  unfold bern
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₀ (sq_nonneg _))
    (mul_le_mul_of_nonneg_left h₁ (by have hh := sub_nonneg.mpr hu; positivity)))
    (mul_le_mul_of_nonneg_left h₂ (sq_nonneg _))

def corr (C : ℝ) (d u : ι → ℝ) (i j : ι) :=
  C*d i*d j + (u i*d j + u j*d i)/2

def mixed (C : ℝ) (d e u v : ι → ℝ) (i j : ι) :=
  C*(d i*e j + e i*d j)/2 + (u i*e j + u j*e i + v i*d j + v j*d i)/4

theorem corr_eval (C : ℝ) (x d u : ι → ℝ) :
    quad x (corr C d u) = C*(lin x d)^2 + lin x u * lin x d := by
  have prod (f g : ι → ℝ) :
      (∑ i, ∑ j, x i*x j*(f i*g j)) = lin x f * lin x g := by
    unfold lin
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have point (i j : ι) :
      x i*x j*corr C d u i j = C*(x i*x j*(d i*d j)) +
        (x i*x j*(u i*d j) + x i*x j*(d i*u j))/2 := by unfold corr; ring
  unfold quad
  simp_rw [point, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div]
  simp_rw [Finset.sum_add_distrib, prod]
  ring


/-- Soundness of all three coefficient tests in the certificate verifier.
C = 1/(2 X_AB); d,e are the scaled endpoint defects; u,v are the
nonnegative endpoint multipliers. L,M,N are normalized Gram factors. -/
theorem bernstein_bound
    (C t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1)
    (x d e u v : ι → ℝ) (hx : ∀ i, 0 ≤ x i) (pu : ∀ i, 0 ≤ u i) (pv : ∀ i, 0 ≤ v i)
    (L M N : ι → κ → ℝ) (A B D R : ι → ι → ℝ)
    (h₀ : ∀ i j, corr C d u i j + gram L i j ≤ A i j)
    (h₁ : ∀ i j, mixed C d e u v i j + gram M i j ≤ B i j)
    (h₂ : ∀ i j, corr C e v i j + gram N i j ≤ D i j)
    (envelope : ∀ i j, bern t (A i j) (B i j) (D i j) ≤ R i j)
    (hd : 0 ≤ lin x (fun i => blend t (d i) (e i))) :
    C * (lin x (fun i => blend t (d i) (e i)))^2 ≤ quad x R := by
  let d' := fun i => blend t (d i) (e i)
  let u' := fun i => blend t (u i) (v i)
  have pu' : 0 ≤ lin x u' := by
    apply Finset.sum_nonneg
    intro i _
    exact mul_nonneg (hx i) (add_nonneg (mul_nonneg (sub_nonneg.mpr hu) (pu i)) (mul_nonneg ht (pv i)))
  have point (i j : ι) :
      corr C d' u' i j + bern t (gram L i j) (gram M i j) (gram N i j) ≤ R i j := by
    refine le_trans ?_ (le_trans (bern_mono ht hu (h₀ i j) (h₁ i j) (h₂ i j)) (envelope i j))
    apply le_of_eq
    unfold corr mixed d' u' blend bern
    ring
  have total : quad x (corr C d' u') + bern t (quad x (gram L)) (quad x (gram M))
      (quad x (gram N)) ≤ quad x R := by
    unfold quad bern
    simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (point i j) (mul_nonneg (hx i) (hx j)))
    unfold bern
    ring
  have gramPos : 0 ≤ bern t (quad x (gram L)) (quad x (gram M)) (quad x (gram N)) := by
    have g := bern_mono ht hu (gram_nonnegative x L) (gram_nonnegative x M) (gram_nonnegative x N)
    simpa [bern] using g
  rw [corr_eval] at total
  exact le_trans (le_add_of_nonneg_right (mul_nonneg pu' hd)) (le_trans (le_add_of_nonneg_right gramPos) total)

/-- A candidate pair triple (BB,AB,AA) contributes the quadratic
t²(BB−1)+t(AB−2)+AA. Separate coefficient minima give a lower envelope. -/
theorem envelope_entry {t a b x y z A B D : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1)
    (left : A ≤ a^2*x+a*y+z)
    (middle : B ≤ a*b*x+(a+b)/2*y+z)
    (right : D ≤ b^2*x+b*y+z) :
    bern t A B D ≤ (blend t a b)^2 * x + blend t a b * y + z := by
  apply le_trans (bern_mono ht hu left middle right)
  apply le_of_eq
  unfold bern blend
  ring

#print axioms stability
#print axioms clones
#print axioms positive_branch
#print axioms bernstein_bound
#print axioms envelope_entry
end
end Harborth.Bridge26
