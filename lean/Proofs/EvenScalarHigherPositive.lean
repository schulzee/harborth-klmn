import EvenStageVertical
import EvenScalarLift

/-! #202, Lemma 10, positive strips. The odd column derivative alone
suffices at each step. Its endpoint m = d gains the next column power. -/
namespace Harborth.EvenStage.General
open Harborth.EvenScalar Harborth.EvenScalar.Grid
noncomputable section
variable {K : Type} [Field K] {a d L c i : ℕ}
variable (G : Grid K (2*a) (2*d)) (φ : EvenScalar.Mask K (2*a) (2*d))

def LaterCap (J : Expansion4 K a d L) (i : ℕ) :=
  ∀ j, J.p j ≠ 0 →
    rowFirst L ((J.f j:ℤ)-d+1) ((J.e j:ℤ)+i-a+1) ((J.g j:ℤ)-d+1) ((J.h j:ℤ)-a+1) ∧
    rowFirst L ((J.f j:ℤ)-d+1) ((J.e j:ℤ)-a+1) ((J.g j:ℤ)-d+1) ((J.h j:ℤ)+i-a+1)

def Box (P : EvenScalar.Tri K) (n : ℕ) :=
  ∀ k, ∀ m < d+n, ∀ l < a+n, G.bracket φ P k m l = 0

lemma box_square {J : Expansion4 K a d L} (cap : LaterCap J i)
    (hi : 1 ≤ i) {n : ℕ} (hn : n < c)
    (base : Box G φ (J.strip (d-1+c)) n)
    (b r t : ℕ) (hr : r ≤ n) (ht : t ≤ n+1) :
    G.OddSquare φ (times (middle (J.strip (d-1+c)) r) b t) := by
  let P := J.strip (d-1+c)
  let T := fun j : Fin J.n => fun s v y =>
    (if J.f j = d-1+c then J.p j else 0) *
      ((s+y) * P s v y * (s^(J.e j+2*b) * v^(J.g j+(2*r+1)) * y^(J.h j+2*t)))
  have e : (fun s v y => (s+y) * times (middle P r) b t s v y ^ 2 * v) =
      fun s v y => ∑ j, T j s v y := by
    funext s v y
    calc
      _ = (s+y) * P s v y * (s^(2*b) * v^(2*r+1) * y^(2*t)) * P s v y := by
        unfold times middle; ring
      _ = _ := by
        conv_lhs => rhs; unfold P Expansion4.strip
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        unfold T EvenScalar.term
        split <;> ring
  change G.H φ (fun s v y => (s+y) * times (middle P r) b t s v y ^ 2 * v) = 0
  rw [e,H_sum]
  apply Finset.sum_eq_zero
  intro j _
  by_cases h : J.f j = d-1+c
  · by_cases z : J.p j = 0
    · simp [H,T,z]
    have hd := G.col
    have co := positive_strip (a:=(a:ℤ)) (d:=(d:ℤ)) (by omega) (by omega) (by omega)
      (cap j z).2
    have van := base (J.e j+2*b) (J.g j+(2*r+1)) (by omega) (J.h j+2*t) (by omega)
    rw [← mul_zero (J.p j),← van]
    simp only [H,bracket,T,if_pos h,Finset.mul_sum]
    unfold P
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun u _ => by ring
  simp [H,T,h]

theorem positive_U [CharP K 2] (ind : G.Independent) (bin : Binary φ)
    {J : Expansion4 K a d L} (cap : LaterCap J i) (hi : 1 ≤ i)
    (base : Box G φ (J.strip (d-1+c)) 0) :
    U G φ (d-1+c) (J.strip (d-1+c)) := by
  have hd := G.col
  have ha := G.row
  suffices ∀ n ≤ c, Box G φ (J.strip (d-1+c)) n by
    exact fun k m hm l hl => this c le_rfl k m (by omega) l (by omega)
  intro n hn
  induction n with
  | zero => exact base
  | succ n ih =>
    intro k m hm l hl
    let r := m-d
    let t := l-a
    have sq := box_square G φ cap hi (by omega : n < c) (ih (by omega)) k r
    have z := G.odd_bracket φ ind bin
      (sq t (by unfold r; omega) (by unfold t; omega))
      (sq (t+1) (by unfold r; omega) (by unfold t; omega))
      (by omega : 0 < a) (by unfold r; omega : m-r ≤ d) (by unfold t; omega : l-t ≤ a)
    rw [zero_add,show l-t+t=l by unfold t; omega] at z
    refine Eq.trans ?_ z
    unfold bracket middle
    congr 1
    funext s v y
    conv_lhs => rw [show v^m = v^(m-r)*v^r by rw [← pow_add]; congr 1; unfold r; omega]
    ring

#print axioms positive_U
end
end Harborth.EvenStage.General
