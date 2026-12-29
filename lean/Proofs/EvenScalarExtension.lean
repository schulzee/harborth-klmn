import EvenScalarSquare
namespace Harborth.EvenScalar.Grid
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d : ℕ}
variable (G : Grid K (2*a) (2*d)) (φ : Mask K (2*a) (2*d))

def times (P : Tri K) (b h : ℕ) : Tri K := fun x v y => P x v y * x^b * y^h

omit [CharP K 2] in
theorem times_mom (P : Tri K) (m k l b h : ℕ) :
    G.mom φ (times P b h) m k l = G.mom φ P m (k+b) (l+h) := by
  unfold mom times
  congr 1
  funext x v y
  ring

theorem sym_shift (ind : G.Independent) (bin : Binary φ)
    {P : Tri K} {b h : ℕ} (z : G.Square φ (times P b h))
    {k m l : ℕ} (hk : k ≤ a) (hm : m < d) (hl : l ≤ a) :
    G.mom φ P m (k+b) (l+h) = G.mom φ P m (l+b) (k+h) := by
  rw [← times_mom,← times_mom]
  rcases lt_or_eq_of_le hl with t|t
  · exact G.square_sym φ ind bin z hk hm t
  rcases lt_or_eq_of_le hk with e|e
  · exact (G.square_sym φ ind bin z hl hm e).symm
  rw [t,e]

theorem bracket_shift (ind : G.Independent) (bin : Binary φ)
    {P : Tri K} {b h : ℕ} (z : G.Square φ (times P b h))
    (z' : G.Square φ (times P b (h+1)))
    {k m l : ℕ} (hk : k < a) (hm : m < d) (hl : l ≤ a) :
    G.bracket φ P (k+b) m (l+h) = 0 := by
  have h1 := G.sym_shift φ ind bin z (k:=k+1) hk hm hl
  have h2 := G.sym_shift φ ind bin z' hk.le hm hl
  rw [show k+1+h = k+(h+1) by omega, ← h2] at h1
  suffices G.bracket φ P (k+b) m (l+h) =
      G.mom φ P m (k+1+b) (l+h) + G.mom φ P m (k+b) (l+(h+1)) by
    rw [this,h1,CharTwo.add_self_eq_zero]
  unfold bracket mom
  rw [← H_add_tri]
  congr 1
  funext x v y
  ring

omit [CharP K 2] in
theorem square_input (J : Coeff K) (b h : ℕ)
    (zero : ∀ e g y, J (d+1) e g y ≠ 0 →
      G.bracket φ (part a d J (d+1)) (e+2*b) g (y+2*h) = 0) :
    G.Square φ (times (part a d J (d+1)) b h) := by
  let P := part a d J (d+1)
  let T : Index a d → Tri K := fun i x v y => J (d+1) i.1 i.2.1 i.2.2 *
    ((x+y) * P x v y * (x^(i.1.val+2*b) * v^i.2.1.val * y^(i.2.2.val+2*h)))
  have eq : (fun x v y => (x+y) * times P b h x v y ^ 2) =
      (fun x v y => ∑ i, T i x v y) := by
    funext x v y
    calc
      _ = ((x+y) * P x v y * (x^(2*b) * y^(2*h))) * P x v y := by unfold times; ring
      _ = _ := by
        conv_lhs => rhs; unfold P part
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by unfold T term; ring
  change G.H φ (fun x v y => (x+y) * times P b h x v y ^ 2) = 0
  rw [eq,H_sum]
  apply Finset.sum_eq_zero
  intro i _
  by_cases z : J (d+1) i.1 i.2.1 i.2.2 = 0
  · simp [H,T,z]
  have h0 := zero _ _ _ z
  rw [← mul_zero (J (d+1) i.1 i.2.1 i.2.2),← h0]
  simp only [H,bracket,Finset.mul_sum,T]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun j _ => ?_
  unfold P
  ring

theorem extend_U (ind : G.Independent) (bin : Binary φ)
    {J : Coeff K} (s : Supported a d J) (ha : 3 ≤ a)
    (z : extract a d J = 0) (br : G.Brackets φ J) :
    G.Extended φ (part a d J (d+1)) := by
  have kill := ((extract_zero ha s).mp z).1
  let P := part a d J (d+1)
  have first (h : ℕ) (hh : h ≤ 2) : G.Square φ (times P 0 h) := by
    apply G.square_input
    intro e g y nz
    have := U_caps (s _ _ _ _ nz)
    have t : e+3 < a := lt_of_not_ge fun h => nz (kill _ _ _ h)
    exact br.2 _ (by omega) _ (by omega) _ (by omega)
  have lift (b : ℕ) (sq : ∀ h ≤ 2, G.Square φ (times P b h))
      (k m l : ℕ) (hk : k < a) (hm : m < d) (hl : l ≤ a+1) :
      G.bracket φ P (k+b) m l = 0 := by
    rcases le_or_gt l a with t|t
    · exact G.bracket_shift φ ind bin (sq 0 (by decide)) (sq 1 (by decide)) hk hm t
    obtain rfl : l = a+1 := by omega
    exact G.bracket_shift φ ind bin (sq 1 (by decide)) (sq 2 (by decide)) hk hm le_rfl
  have second (h : ℕ) (hh : h ≤ 2) : G.Square φ (times P 1 h) := by
    apply G.square_input
    intro e g y nz
    have := U_caps (s _ _ _ _ nz)
    exact lift 0 first _ _ _ (by omega) (by omega) (by omega)
  intro k hk m hm l hl
  rcases lt_or_eq_of_le hk with t|t
  · exact lift 0 first k m l t hm hl
  rw [show k = a-1+1 by omega]
  exact lift 1 second _ _ _ (by omega) hm hl

#print axioms extend_U
end
end Harborth.EvenScalar.Grid
