import TripTwo

/-!
Continuous-arc consequences of the size-two proof for the two bridge
papers. These do not rely on a Zarankiewicz hypothesis, a finite horizon
lower bound, or the certificate computations in those papers.
-/
namespace Harborth.TripArc
open Harborth.MainConjecture

private theorem family (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    cr 2 m n = z m*n + Z (m+2) n ∧ Upper.rectilinear 2 m n = cr 2 m n := by
  obtain ⟨a,b,c,_⟩ := k2mn m n hm hn
  have shift : z (m+2) = z m + m := by
    rw [z_add,show z 2 = 0 by rfl]
    omega
  rw [a,b,c,Z,shift]
  exact ⟨by ring,rfl⟩

theorem k24n (n : ℕ) (hn : 0 < n) :
    cr 2 4 n = 2*n + Z 6 n ∧ Upper.rectilinear 2 4 n = cr 2 4 n :=
  family 4 n (by decide) hn

theorem k25n (n : ℕ) (hn : 0 < n) :
    cr 2 5 n = 4*n + Z 7 n ∧ Upper.rectilinear 2 5 n = cr 2 5 n :=
  family 5 n (by decide) hn

theorem k26n (n : ℕ) (hn : 0 < n) :
    cr 2 6 n = 6*n + Z 8 n ∧ Upper.rectilinear 2 6 n = cr 2 6 n :=
  family 6 n (by decide) hn

theorem k26_even (r : ℕ) (hr : 0 < r) : cr 2 6 (2*r) = 12*r^2 := by
  rw [(k26n _ (by omega)).1,Z,show z 8 = 12 by rfl,z_even]
  cases r with
  | zero => contradiction
  | succ r => rw [Nat.succ_sub_one]; ring

theorem k25_horizon :
    cr 2 5 5 = 56 ∧ cr 2 5 6 = 78 ∧ cr 2 5 7 = 109 ∧
    cr 2 5 8 = 140 ∧ cr 2 5 9 = 180 ∧ cr 2 5 10 = 220 :=
  ⟨(k25n 5 (by decide)).1, (k25n 6 (by decide)).1, (k25n 7 (by decide)).1,
   (k25n 8 (by decide)).1, (k25n 9 (by decide)).1, (k25n 10 (by decide)).1⟩

theorem k26_horizon :
    cr 2 6 6 = 108 ∧ cr 2 6 7 = 150 ∧ cr 2 6 8 = 192 ∧
    cr 2 6 9 = 246 ∧ cr 2 6 10 = 300 :=
  ⟨(k26n 6 (by decide)).1, (k26n 7 (by decide)).1, (k26n 8 (by decide)).1,
   (k26n 9 (by decide)).1, (k26n 10 (by decide)).1⟩

#print axioms k24n
#print axioms k25n
#print axioms k26n
#print axioms k26_even
#print axioms k25_horizon
#print axioms k26_horizon
end Harborth.TripArc
