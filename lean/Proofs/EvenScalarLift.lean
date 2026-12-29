import EvenScalarOdd
import EvenScalarHalf
namespace Harborth.EvenScalar.Grid
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d : ℕ}
variable (G : Grid K (2*a) (2*d)) (φ : Mask K (2*a) (2*d))

theorem odd_shift (ind : G.Independent) (bin : Binary φ)
    {P : Tri K} {b h : ℕ} (z : G.OddSquare φ (times P b h))
    {k m l : ℕ} (hk : k ≤ a) (hm : m ≤ d) (hl : l ≤ a) :
    G.mom φ P m (k+b) (l+h) = G.mom φ P m (l+b) (k+h) := by
  rw [← times_mom,← times_mom]
  rcases lt_or_eq_of_le hl with t|t
  · exact G.odd_sym φ ind bin z hk hm t
  rcases lt_or_eq_of_le hk with e|e
  · exact (G.odd_sym φ ind bin z hl hm e).symm
  rw [t,e]

theorem odd_bracket (ind : G.Independent) (bin : Binary φ)
    {P : Tri K} {b h : ℕ} (z : G.OddSquare φ (times P b h))
    (z' : G.OddSquare φ (times P b (h+1)))
    {k m l : ℕ} (hk : k < a) (hm : m ≤ d) (hl : l ≤ a) :
    G.bracket φ P (k+b) m (l+h) = 0 := by
  have h1 := G.odd_shift φ ind bin z (k:=k+1) hk hm hl
  have h2 := G.odd_shift φ ind bin z' hk.le hm hl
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
theorem odd_input (J : Coeff K) (f b h r : ℕ)
    (zero : ∀ e g y, J f e g y ≠ 0 →
      G.bracket φ (part a d J f) (e+2*b) (g+(2*r+1)) (y+2*h) = 0) :
    G.OddSquare φ (fun x v y => times (part a d J f) b h x v y * v^r) := by
  let P := part a d J f
  let T : Index a d → Tri K := fun i x v y => J f i.1 i.2.1 i.2.2 *
    ((x+y) * P x v y * (x^(i.1.val+2*b) * v^(i.2.1.val+(2*r+1)) * y^(i.2.2.val+2*h)))
  have eq : (fun x v y => (x+y) * (times P b h x v y * v^r) ^ 2 * v) =
      (fun x v y => ∑ i, T i x v y) := by
    funext x v y
    calc
      _ = ((x+y) * P x v y * (x^(2*b) * y^(2*h) * v^(2*r+1))) * P x v y := by unfold times; ring
      _ = _ := by
        conv_lhs => rhs; unfold P part
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by unfold T term; ring
  change G.H φ (fun x v y => (x+y) * (times P b h x v y * v^r) ^ 2 * v) = 0
  rw [eq,H_sum]
  apply Finset.sum_eq_zero
  intro i _
  by_cases z : J f i.1 i.2.1 i.2.2 = 0
  · simp [H,T,z]
  have h0 := zero _ _ _ z
  rw [← mul_zero (J f i.1 i.2.1 i.2.2),← h0]
  simp only [H,bracket,Finset.mul_sum,T]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun j _ => ?_
  unfold P
  ring

#print axioms odd_input
end
end Harborth.EvenScalar.Grid
