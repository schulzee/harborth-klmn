import EvenScalarStrips
import EvenScalarSparse
namespace Harborth.EvenScalar
noncomputable section
variable {K : Type} [Field K] {a d : ℕ}

/-- L + its column exchange at p = d-2, d-1. -/
def corr (J : Coeff K) (p q e h : ℕ) :=
  if q < p then A J p q e h else if p < q then A J q p e h else 0

def Δ (a d : ℕ) (J : Coeff K) (p : ℕ) : Tri K :=
  fun x v y => ∑ g : Fin (d+2), ∑ e : Fin (a+2), ∑ h : Fin (a+2),
    (term (A J p g e h) e g h x v y +
     term (corr J p g e h) (min e.val (a-3)) g (h.val+(e.val-(a-3))) x v y)

theorem corr_low {J : Coeff K} (s : Supported a d J) (hd : 3 ≤ d) {q e h : ℕ}
    (w : corr J (d-2) q e h ≠ 0) :
    q ≤ d-1 ∧ e ≤ a+1 ∧ h ≤ a+1 ∧ e+h ≤ 2*a-2 := by
  unfold corr at w
  split at w
  · exact A_low s hd w
  next hq =>
    split at w
    next g =>
      by_cases hq' : d ≤ q
      · have := A_top s hq' w
        omega
      have eq : q = d-1 := by omega
      rw [eq] at w
      have := A_high s hd w
      have := (s _ _ _ _ (A_nonzero w).choose_spec.2).1
      unfold caps at this
      omega
    next => contradiction

theorem corr_high {J : Coeff K} (s : Supported a d J) (hd : 3 ≤ d) (q e h : ℕ) :
    corr J (d-1) q e h = A J (d-1) q e h := by
  unfold corr
  split
  · rfl
  next g =>
    have z : A J (d-1) q e h = 0 := by
      by_contra nz
      have := A_high s hd nz
      omega
    rw [z]
    split
    next g' =>
      by_contra nz
      have := A_top s (by omega) nz
      omega
    next => rfl

theorem delta_low {J : Coeff K} (s : Supported a d J) (ha : 3 ≤ a) (hd : 3 ≤ d) :
    Box (a+1) (d-1) (a+1) (Δ a d J (d-2)) := by
  unfold Δ
  apply Box.sum
  intro g
  apply Box.sum
  intro e
  apply Box.sum
  intro h
  apply Box.add
  · apply term_box; intro z
    have := A_low s hd z
    omega
  · apply term_box; intro z
    have := corr_low s hd z
    omega

theorem delta_high {J : Coeff K} (s : Supported a d J) (ha : 3 ≤ a) (hd : 3 ≤ d) :
    Box (a-1) (d-2) (a-1) (Δ a d J (d-1)) := by
  unfold Δ
  apply Box.sum
  intro g
  apply Box.sum
  intro e
  apply Box.sum
  intro h
  apply Box.add
  · apply term_box; intro z
    have := A_high s hd z
    omega
  · apply term_box; intro z
    rw [corr_high s hd] at z
    have := A_high s hd z
    omega

def diag (a : ℕ) (J : Coeff K) (p q : ℕ) (x : K) :=
  ∑ e : Fin (a+2), ∑ h : Fin (a+2), A J p q e h * (x ^ e.val * x ^ h.val)

def Alternating (a : ℕ) (J : Coeff K) (p : ℕ) :=
  ∀ q x, diag a J p q x = if q < p then diag a J p q x else
    if p < q then diag a J q p x else 0

variable [CharP K 2]
theorem delta_diag {J : Coeff K} {p : ℕ} (alt : Alternating a J p) (x v : K) :
    Δ a d J p x v x = 0 := by
  unfold Δ
  apply Finset.sum_eq_zero
  intro g _
  have eq (e h : ℕ) (c : K) :
      term c (min e (a-3)) g (h+(e-(a-3))) x v x =
        c * (x^e * x^h) * v^g.val := by
    have exp : min e (a-3) + (h+(e-(a-3))) = e+h := by omega
    unfold term
    rw [mul_right_comm (x ^ min e (a-3)),← pow_add,exp,pow_add]
    ring
  have eq' (e h : ℕ) (c : K) : term c e g h x v x = c * (x^e * x^h) * v^g.val := by
    unfold term; ring
  simp only [eq,eq',Finset.sum_add_distrib,← Finset.sum_mul]
  have z : (∑ e : Fin (a+2), ∑ h : Fin (a+2),
        corr J p g e h * (x^e.val * x^h.val)) = diag a J p g x := by
    symm
    refine (alt g x).trans ?_
    unfold corr
    split
    · rfl
    split
    · rfl
    simp
  rw [z]
  exact CharTwo.add_self_eq_zero _

theorem delta_high_zero {J : Coeff K} (s : Supported a d J) (ha : 3 ≤ a) (hd : 3 ≤ d)
    (z : extract a d J = 0) : Δ a d J (d-1) = 0 := by
  obtain ⟨u,t⟩ := (extract_zero ha s).mp z
  funext x v y
  unfold Δ
  refine Finset.sum_eq_zero fun g _ => Finset.sum_eq_zero fun e _ => Finset.sum_eq_zero fun h _ => ?_
  rw [corr_high s hd]
  by_cases nz : A J (d-1) g e h = 0
  · simp [term,nz]
  obtain ⟨i,_,w⟩ := A_nonzero nz
  have sh := (s _ _ _ _ w).1
  unfold caps at sh
  have le : e.val ≤ a-3 := by
    by_contra gt
    rcases show d-1+1+i = d ∨ d-1+1+i = d+1 by omega with eq|eq <;> rw [eq] at w
    · exact w (t _ _ _ (by omega))
    exact w (u _ _ _ (by omega))
  rw [min_eq_left le,Nat.sub_eq_zero_of_le le]
  exact CharTwo.add_self_eq_zero _

#print axioms delta_diag
#print axioms delta_high_zero
end
end Harborth.EvenScalar
