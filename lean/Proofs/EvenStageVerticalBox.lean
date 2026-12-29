import EvenScalarExtension
/-! Card 202, Lemma 8. The variables of the transposed grid are
(u,Y,v). The square input uses (5), with no bound on the order. -/
namespace Harborth.EvenStage.General
open Harborth.EvenScalar Harborth.EvenScalar.Grid
noncomputable section
variable {K : Type} [Field K] {a d t L : ℕ}
variable (G : Grid K (2*d) (2*a)) (φ : Mask K (2*d) (2*a))

def Bound (a d t L f g h : ℕ) :=
  f+2*t+1 ≤ d+L ∧ g+t+2+(f+t+1-d) ≤ d ∧ h+t+1+(f+t+1-d) ≤ a

def Expansion (a d t L : ℕ) (Q : EvenScalar.Tri K) :=
  ∃ (n : ℕ) (p : Fin n → K) (f g h : Fin n → ℕ),
    (∀ i, p i ≠ 0 → Bound a d t L (f i) (g i) (h i)) ∧
    Q = fun u y v => ∑ i, term (p i) (f i) (h i) (g i) u y v

def InitialBox (t L : ℕ) (Q : EvenScalar.Tri K) :=
  ∀ r m l, r < d+L → m < d+t → l < a+t → r+m+2 ≤ 2*d → r+l+2 ≤ a+d →
    G.bracket φ Q r l m = 0

def FullBox (t : ℕ) (Q : EvenScalar.Tri K) :=
  ∀ x ≤ t, ∀ r < d+x, ∀ m < d+(t-x-1), ∀ l < a+(t-x), G.bracket φ Q r l m = 0

def middle (Q : EvenScalar.Tri K) (j : ℕ) : EvenScalar.Tri K := fun u y v => Q u y v * y^j

lemma square_box {Q : EvenScalar.Tri K} (cap : Expansion a d t L Q) (base : InitialBox G φ t L Q)
    {x i j : ℕ} (hx : x ≤ t) (hi : i ≤ t-x) (hj : j ≤ t-x) :
    G.Square φ (times (middle Q j) x i) := by
  obtain ⟨n,p,f,g,h,deg,eq⟩ := cap
  let T := fun b : Fin n => fun u y v =>
    p b * ((u+v) * Q u y v * (u^(f b+2*x) * y^(h b+2*j) * v^(g b+2*i)))
  have e : (fun u y v => (u+v) * times (middle Q j) x i u y v ^ 2) =
      fun u y v => ∑ b, T b u y v := by
    funext u y v
    calc
      _ = (u+v) * Q u y v * (u^(2*x) * y^(2*j) * v^(2*i)) * Q u y v := by
        unfold times middle; ring
      _ = _ := by
        conv_lhs => rhs; rw [eq]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun b _ => by unfold T term; ring
  unfold Square
  rw [e,H_sum]
  apply Finset.sum_eq_zero
  intro b _
  by_cases z : p b = 0
  · simp [T,z,H]
  have bounds := deg b z
  unfold Bound at bounds
  have van := base (f b+2*x) (g b+2*i) (h b+2*j)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [← mul_zero (p b),← van]
  simp only [H,bracket,Finset.mul_sum,T]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun s _ => by ring

variable [CharP K 2] {Q : EvenScalar.Tri K}
omit [CharP K 2] in
lemma bracket_mom (r l m : ℕ) :
    G.bracket φ Q r l m = G.mom φ Q l (r+1) m + G.mom φ Q l r (m+1) := by
  unfold bracket mom
  rw [← H_add_tri]
  congr 1
  funext u y v
  ring

lemma interior_box (ind : G.Independent) (bin : Binary φ)
    (cap : Expansion a d t L Q) (base : InitialBox G φ t L Q)
    {x r m l : ℕ} (hx : x < t) (hr : r < d+x) (hm : m < d+(t-x-1))
    (hl : l < a+(t-x)) : G.bracket φ Q r l m = 0 := by
  have ha := G.col
  let b := r-(d-1)
  let i := m-(d-1)
  let j := l-(a-1)
  have hb : b ≤ x := by unfold b; omega
  have hi : i+1 ≤ t-b := by unfold i; omega
  have hj : j ≤ t-b := by unfold j; omega
  have z := G.bracket_shift φ ind bin
    (square_box G φ cap base (by omega : b ≤ t) (by omega : i ≤ t-b) hj)
    (square_box G φ cap base (by omega : b ≤ t) hi hj)
    (by unfold b; have := G.row; omega : r-b < d)
    (by unfold j; omega : l-j < a)
    (by unfold i; omega : m-i ≤ d)
  rw [show r-b+b=r by unfold b; omega,show m-i+i=m by unfold i; omega] at z
  refine Eq.trans ?_ z
  unfold bracket middle
  congr 1
  funext u y v
  conv_lhs => rw [show y^l = y^(l-j)*y^j by rw [← pow_add]; congr 1; unfold j; omega]
  ring


theorem vertical_boxes (ind : G.Independent) (bin : Binary φ)
    (ht : 1 ≤ t) (cap : Expansion a d t L Q) (base : InitialBox G φ t L Q) :
    FullBox G φ t Q := by
  intro x hx r hr m hm l hl
  by_cases h : x<t
  · exact interior_box G φ ind bin cap base h hr hm hl
  have small (r) (hr : r < d+t-1) (m) (hm : m < d) :
      G.bracket φ Q r l m = 0 :=
    interior_box G φ ind bin cap base (by omega : t-1 < t)
      (by omega) (by omega) (by omega)
  by_cases sr : r < d+t-1
  · exact small r sr m (by omega)
  have step (n : ℕ) (hn : m+n < d) :
      G.mom φ Q l (m+t+n) (d-n) = G.mom φ Q l (m+t) d := by
    induction n with
    | zero => simp
    | succ n ih =>
      have e := small (m+t+n) (by omega) (d-(n+1)) (by omega)
      rw [bracket_mom,← CharTwo.sub_eq_add,sub_eq_zero,
        show d-(n+1)+1=d-n by omega] at e
      exact e.trans (ih (by omega))
  have move := step (d-1-m) (by omega)
  rw [show m+t+(d-1-m)=r by omega,show d-(d-1-m)=m+1 by omega] at move
  have sq : G.Square φ (times Q t 0) := by
    have me : middle Q 0 = Q := by funext u y v; simp [middle]
    simpa only [me] using
      square_box G φ cap base le_rfl (by omega : 0 ≤ t-t) (by omega : 0 ≤ t-t)
  have e := G.sym_shift φ ind bin sq (k:=d) le_rfl (by omega : l < a) (by omega : m ≤ d)
  rw [bracket_mom,← CharTwo.sub_eq_add,sub_eq_zero,move,show r+1=d+t by omega]
  exact e

#print axioms vertical_boxes
end
end Harborth.EvenStage.General

