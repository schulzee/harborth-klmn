import HarborthCore
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Choose.Basic

/-! Frozen v1, D1.1, D1.2, D5.3, numerical parts of L5.4 and §11.
All local copy counts are inputs, not a claim of topological realizability. -/
namespace Harborth.Even47.Parity
open Harborth.MainConjecture
set_option maxHeartbeats 1200000

theorem cyclic (l m n : ℕ) : H l m n =
    z l*(z m + m*n/2) + z m*(z n + n*l/2) + z n*(z l + l*m/2) := by
  unfold H
  rw [Nat.mul_comm n l]
  ring

def eps (n : ℕ) : ℤ := ↑(n % 2)
def half (m n : ℕ) : ℤ := ↑(m*n/2 : ℕ)

theorem eps_two (n : ℕ) : eps (2*n) = 0 := by unfold eps; omega

theorem z_fourfold (n : ℕ) : 4*(z n : ℤ) = (n:ℤ)^2 - 2*n + eps n := by
  rcases (show n = 2*(n/2) ∨ n = 2*(n/2)+1 by omega) with h|h
  · generalize n/2 = r at h
    subst n
    rw [z_even, eps_two]
    cases r with
    | zero => norm_num
    | succ r => rw [Nat.succ_sub_one]; push_cast; ring
  · generalize n/2 = r at h
    subst n
    rw [z_odd, show eps (2*r+1) = 1 by unfold eps; omega]
    push_cast
    ring

theorem half_two (m n : ℕ) : 2*half m n = (m:ℤ)*n - eps m*eps n := by
  have h : (m*n)%2 = (m%2)*(n%2) := by
    rw [Nat.mul_mod, Nat.mod_eq_of_lt (show m%2*(n%2) < 2 by
      have hm : m%2 = 0 ∨ m%2 = 1 := by omega
      rcases hm with h|h <;> rw [h] <;> omega)]
  unfold half eps
  rw [← Int.natCast_mul, ← Int.natCast_mul, ← h]
  omega

theorem z_sum (m n : ℕ) : z (m+n) = z m + z n + m*n/2 := by
  have h : eps (m+n) = eps m + eps n - 2*eps m*eps n := by
    unfold eps
    rcases (show m%2 = 0 ∨ m%2 = 1 by omega) with e|e <;> rw [e] <;> omega
  have s := z_fourfold (m+n)
  rw [h] at s
  push_cast at s
  have hs : (z (m+n):ℤ) = z m + (z n : ℤ) + half m n := by
    linarith only [s, z_fourfold m, z_fourfold n, half_two m n]
  unfold half at hs
  exact_mod_cast hs

theorem z_double (n : ℕ) : (z (2*n):ℤ) = 4*(z n:ℤ)+n-eps n := by
  have s := z_fourfold (2*n)
  rw [eps_two] at s
  push_cast at s
  linarith only [s,z_fourfold n]

theorem z_scale (t n : ℕ) (hn : eps n = 0) :
    (z (t*n):ℤ) = (t:ℤ)^2*z n + n*(t.choose 2 : ℤ) := by
  have ht : 2*(t.choose 2 : ℤ) = (t:ℤ)^2 - t := by
    cases t with
    | zero => norm_num
    | succ t =>
      rw [Nat.choose_two_right, Nat.succ_sub_one]
      have hd : 2 ∣ (t+1)*t := by
        rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod]
        rcases (show t%2 = 0 ∨ t%2 = 1 by omega) with e|e
        · simp [e]
        · rw [e, show (t+1)%2 = 0 by omega]
      have he := Nat.mul_div_cancel' hd
      rw [← show ((2:ℕ):ℤ) = 2 by rfl, ← Int.natCast_mul, he]
      push_cast
      ring
  have h := z_fourfold (t*n)
  have e : eps (t*n) = 0 := by
    unfold eps at *
    rw [Nat.mul_mod, show n%2 = 0 by omega]
    simp
  rw [e] at h
  push_cast at h
  have a := z_fourfold n
  rw [hn] at a
  linarith only [h, congrArg (fun a : ℤ => (t:ℤ)^2 * a) a, congrArg (fun a : ℤ => (n:ℤ)*a) ht]


structure Six where
  ab : ℤ
  ac : ℤ
  bc : ℤ
  a : ℤ
  b : ℤ
  c : ℤ

def Six.total (w : Six) := w.ab+w.ac+w.bc+w.a+w.b+w.c
def Six.gap (w : Six) (l m n : ℕ) : Six :=
  ⟨w.ab-z l*(z m:ℤ), w.ac-z l*(z n:ℤ), w.bc-z m*(z n:ℤ),
    w.a-z l*half m n, w.b-z m*half l n, w.c-z n*half l m⟩

theorem gap_total (w : Six) (l m n : ℕ) :
    (w.gap l m n).total = w.total-H l m n := by
  unfold Six.total Six.gap H half
  push_cast
  ring

/-- Copy the last part, then relabel (A,B,C) as (C,A,B). -/
def Six.step (w : Six) (l m t : ℕ) (cost : ℤ) : Six :=
  ⟨(t:ℤ)^2*w.ac+cost*z l, (t:ℤ)^2*w.bc+cost*z m, w.ab,
    (t:ℤ)^2*w.c+cost*half l m, t*w.a, t*w.b⟩

def Six.copy (w : Six) (l m n t : ℕ) := w.step l m t (n*(t.choose 2 : ℤ))

theorem half_scale (m n t : ℕ) (hn : eps n = 0) :
    half m (t*n) = t*half m n := by
  have e : eps (t*n) = 0 := by
    unfold eps at *
    rw [Nat.mul_mod, show n%2 = 0 by omega]
    simp
  have h := half_two m (t*n)
  rw [e] at h
  push_cast at h
  have a := half_two m n
  rw [hn] at a
  linarith only [h, congrArg (fun b : ℤ => (t:ℤ)*b) a]

theorem half_comm (m n : ℕ) : half m n = half n m := by unfold half; rw [Nat.mul_comm]

theorem even_step (w : Six) (l m n t : ℕ) (hn : eps n = 0) :
    (w.copy l m n t).gap (t*n) l m = (w.gap l m n).step l m t 0 := by
  unfold Six.copy Six.gap Six.step
  rw [half_comm (t*n) m, half_comm (t*n) l, z_scale t n hn, half_scale m n t hn, half_scale l n t hn]
  dsimp only
  congr 1 <;> ring

def Six.all (w : Six) (l m n t : ℕ) :=
  ((w.copy l m n t).copy (t*n) l m t).copy (t*m) (t*n) l t

theorem scaling (w : Six) (l m n t : ℕ)
    (hl : eps l = 0) (hm : eps m = 0) (hn : eps n = 0) :
    (w.all l m n t).total-H (t*l) (t*m) (t*n) = (t:ℤ)^4*(w.total-H l m n) := by
  unfold Six.all
  rw [← gap_total, even_step _ _ _ _ _ hl, even_step _ _ _ _ _ hm,
    even_step _ _ _ _ _ hn, ← gap_total w]
  simp only [Six.total, Six.step]
  ring

def Six.twice (g : Six) (l m n : ℕ) : Six :=
  ⟨4*g.ac+eps n*z l, 4*g.bc+eps n*z m, g.ab, 4*g.c+eps n*half l m,
    2*g.a-eps n*eps m*z l, 2*g.b-eps n*eps l*z m⟩

theorem one_doubling (w : Six) (l m n : ℕ) :
    (w.copy l m n 2).gap (2*n) l m = (w.gap l m n).twice l m n := by
  have hh (x : ℕ) : half x (2*n) = 2*half x n + eps x*eps n := by
    have h := half_two x (2*n)
    rw [eps_two] at h
    push_cast at h
    linarith only [h, half_two x n]
  unfold Six.copy Six.gap Six.step Six.twice
  rw [half_comm (2*n) m, half_comm (2*n) l, z_double, hh m, hh l, show Nat.choose 2 2 = 1 from rfl]
  push_cast
  congr 1 <;> ring


/-- Charges in chronological order, with denominator 16 cleared. -/
def charges (l m n : ℕ) : ℤ :=
  eps n*(4*z (l+m)-8*(eps m*z l+eps l*z m)) +
  eps m*(4*z l+(z (2*n):ℤ)+2*l*n-2*eps l*z (2*n)) +
  eps l*((z (2*m):ℤ)+z (2*n)+2*m*n)

theorem three_charges (w : Six) (l m n : ℕ) :
    (w.all l m n 2).total-H (2*l) (2*m) (2*n) =
    16*(w.total-H l m n)+charges l m n := by
  have hh (x y : ℕ) : half (2*x) y = (x:ℤ)*y := by
    unfold half
    rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
    push_cast
    rfl
  unfold Six.all
  rw [← gap_total, one_doubling, one_doubling, one_doubling, ← gap_total w]
  simp only [Six.total, Six.twice, eps_two, hh, charges, z_sum]
  unfold half
  push_cast
  ring

inductive Ordered (l m n : ℕ) : Prop where
  | allEven : eps l = 0 → eps m = 0 → eps n = 0 → Ordered l m n
  | oneOdd : eps l = 0 → eps m = 0 → eps n = 1 → Ordered l m n
  | twoOdd : eps l = 0 → eps m = 1 → eps n = 1 → n ≤ m → Ordered l m n
  | allOdd : eps l = 1 → eps m = 1 → eps n = 1 → m ≤ l → m ≤ n → Ordered l m n

/-- D1.2, in units of 1/16, for the prescribed ordering of whole parts. -/
def loss16 (l m n : ℕ) : ℤ :=
  if eps n = 0 then 0
  else if eps m = 0 then 4*z (l+m)
  else if eps l = 0 then 4*((z m:ℤ)+z n)+n-1+2*l*((m:ℤ)+n)
  else 2*((l:ℤ)*m+l*(n:ℤ)+m*(n:ℤ)-1)+m-1

theorem charges_eq {l m n : ℕ} (ord : Ordered l m n) :
    charges l m n = loss16 l m n := by
  have h := half_two l m
  unfold charges loss16
  rw [z_sum, z_double m, z_double n]
  unfold half at h
  push_cast
  cases ord with
  | allEven a b c | oneOdd a b c | twoOdd a b c _ | allOdd a b c _ _ =>
    norm_num [a,b,c] at h ⊢ <;> linarith only [h]

theorem three_doublings (w : Six) {l m n : ℕ} (ord : Ordered l m n) :
    (w.all l m n 2).total-H (2*l) (2*m) (2*n) =
    16*(w.total-H l m n)+loss16 l m n := by rw [three_charges, charges_eq ord]

theorem correction (w : Six) {l m n : ℕ} (ord : Ordered l m n)
    (evenBound : (H (2*l) (2*m) (2*n):ℤ) ≤ (w.all l m n 2).total) :
    16*(H l m n:ℤ) ≤ 16*w.total + loss16 l m n := by
  linarith only [three_doublings w ord, evenBound]

theorem further_copies (w : Six) {l m n : ℕ} (ord : Ordered l m n) (t : ℕ) :
    ((w.all l m n 2).all (2*l) (2*m) (2*n) t).total-H (t*(2*l)) (t*(2*m)) (t*(2*n)) =
    (t:ℤ)^4*(16*(w.total-H l m n)+loss16 l m n) := by
  rw [scaling _ _ _ _ _ (eps_two l) (eps_two m) (eps_two n), three_doublings w ord]

#print axioms scaling
#print axioms one_doubling
#print axioms three_doublings
#print axioms correction
#print axioms further_copies
end Harborth.Even47.Parity
