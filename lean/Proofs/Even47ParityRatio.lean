import Even47Parity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.GCongr

/-! L11.3. A quantitative estimate uniform in the two smaller parts
replaces the paper's subsequence argument. -/
namespace Harborth.Even47.Parity
open Harborth.MainConjecture Filter
set_option maxHeartbeats 900000

theorem z_upper (n : ℕ) : z n ≤ n^2 := by
  unfold z
  rw [sq]
  exact Nat.mul_le_mul (by omega) (by omega)

theorem z_lower (n : ℕ) (hn : 4 ≤ n) : n^2 ≤ 8*z n := by
  have h := z_fourfold n
  have a : 0 ≤ eps n := by unfold eps; omega
  have b : (4:ℤ) ≤ n := by omega
  have s : (n:ℤ)^2 ≤ 8*z n := by nlinarith
  exact_mod_cast s

theorem loss_upper {l m n M : ℕ} (a : l ≤ M) (b : m ≤ M) (c : n ≤ M) :
    loss16 l m n ≤ 16*(M:ℤ)^2 := by
  have s (x y : ℕ) (hx : x ≤ M) (hy : y ≤ M) : (x:ℤ)*y ≤ (M:ℤ)^2 := by
    exact_mod_cast (show x*y ≤ M^2 by rw [sq]; exact Nat.mul_le_mul hx hy)
  have p := s l m a b
  have q := s l n a c
  have r := s m n b c
  have v : (M:ℤ) ≤ (M:ℤ)^2 := by
    exact_mod_cast (show M ≤ M^2 by nlinarith)
  have f (x : ℕ) (hx : x ≤ M) : (z x : ℤ) ≤ (M:ℤ)^2 :=
    by exact_mod_cast ((z_upper x).trans (Nat.pow_le_pow_left hx 2))
  have e : (z (l+m):ℤ) ≤ ((M:ℤ)+M)^2 := by
    exact_mod_cast ((z_upper (l+m)).trans (Nat.pow_le_pow_left (Nat.add_le_add a b) 2))
  have bn : (m:ℤ) ≤ M := by omega
  have cn : (n:ℤ) ≤ M := by omega
  unfold loss16
  split_ifs <;> nlinarith [f m b, f n c]

def Reorder (x y M l m n : ℕ) : Prop :=
  (l=x ∧ m=y ∧ n=M) ∨ (l=x ∧ m=M ∧ n=y) ∨ (l=y ∧ m=x ∧ n=M) ∨
  (l=y ∧ m=M ∧ n=x) ∨ (l=M ∧ m=x ∧ n=y) ∨ (l=M ∧ m=y ∧ n=x)

theorem reorder_H {x y M l m n : ℕ} (p : Reorder x y M l m n) :
    H l m n = H x y M := by
  rcases p with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> simp only [H,Nat.mul_comm] <;> ring

theorem exists_ordered {x y M : ℕ} (xy : x ≤ y) (ym : y ≤ M) :
    ∃ l m n, Reorder x y M l m n ∧ Ordered l m n := by
  have e (n : ℕ) : eps n = 0 ∨ eps n = 1 := by unfold eps; omega
  rcases e x with a|a <;> rcases e y with b|b <;> rcases e M with c|c
  · exact ⟨x,y,M,by simp [Reorder],.allEven a b c⟩
  · exact ⟨x,y,M,by simp [Reorder],.oneOdd a b c⟩
  · exact ⟨x,M,y,by simp [Reorder],.oneOdd a c b⟩
  · exact ⟨x,M,y,by simp [Reorder],.twoOdd a c b ym⟩
  · exact ⟨y,M,x,by simp [Reorder],.oneOdd b c a⟩
  · exact ⟨y,M,x,by simp [Reorder],.twoOdd b c a (xy.trans ym)⟩
  · exact ⟨M,y,x,by simp [Reorder],.twoOdd c b a xy⟩
  · exact ⟨y,x,M,by simp [Reorder],.allOdd b a c xy (xy.trans ym)⟩

theorem H_split (x y M : ℕ) : H x y M =
    z (x+y)*z M + z x*z y + z x*(y*M/2) + z y*(x*M/2) := by
  rw [H,z_sum]
  ring

theorem z_even_loss (M : ℕ) : z M ≤ z (2*(M/2)) + M := by
  rcases (show M = 2*(M/2) ∨ M = 2*(M/2)+1 by omega) with h|h
  · exact (congrArg z h).le.trans (Nat.le_add_right _ _)
  · generalize M/2 = a at *
    subst M
    rw [z_odd,z_even]
    cases a with
    | zero => decide
    | succ a => rw [Nat.succ_sub_one]; nlinarith

def cost (B : ℕ) := (B+B)^2 + (B^2)^2 + 2*B^2*B

theorem small_side {x y M w B : ℕ} (xy : x ≤ y) (yb : y ≤ B) (hm : 4 ≤ M)
    (bip : z (x+y)*z (2*(M/2)) ≤ w) :
    H x y M ≤ w + cost B * M := by
  have xb := xy.trans yb
  have sx := (z_upper x).trans (Nat.pow_le_pow_left xb 2)
  have sy := (z_upper y).trans (Nat.pow_le_pow_left yb 2)
  have sxy := (z_upper (x+y)).trans (Nat.pow_le_pow_left (Nat.add_le_add xb yb) 2)
  have p := Nat.mul_le_mul_left (z (x+y)) (z_even_loss M)
  rw [Nat.mul_add] at p
  have u : z x*z y ≤ (B^2)^2*M := by
    rw [sq (B^2)]
    exact (Nat.mul_le_mul sx sy).trans (Nat.le_mul_of_pos_right _ (by omega))
  have v := Nat.mul_le_mul sx ((Nat.div_le_self (y*M) 2).trans (Nat.mul_le_mul_right M yb))
  have t := Nat.mul_le_mul sy ((Nat.div_le_self (x*M) 2).trans (Nat.mul_le_mul_right M xb))
  rw [H_split]
  unfold cost
  linarith only [p,bip,u,v,t,Nat.mul_le_mul_right M sxy]


def cutoff (k : ℕ) := 4 + 8*k*cost (8*k+4)

/-- For any k, a relative error ≤ 1/k follows above a uniform cutoff. -/
theorem uniform_bound {x y M w : ℕ} (k : ℕ) (xy : x ≤ y) (_ym : y ≤ M)
    (hp : 0 < H x y M) (big : cutoff k ≤ M)
    (quad : H x y M ≤ w + M^2) (bip : z (x+y)*z (2*(M/2)) ≤ w) :
    k*H x y M ≤ k*w + H x y M := by
  unfold cutoff at big
  have hm : 4 ≤ M := by omega
  have hz := z_lower M hm
  by_cases hy : y ≤ 8*k+4
  · have a := small_side xy hy hm bip
    have hsum : 0 < z (x+y) := by
      by_contra! h
      have h0 := z_sum x y
      have h1 : z x = 0 := by omega
      have h2 : z y = 0 := by omega
      rw [H_split,h1,h2,show z (x+y) = 0 by omega] at hp
      simp at hp
    have hh : z M ≤ H x y M := by
      rw [H_split]
      have u := Nat.le_mul_of_pos_left (z M) hsum
      omega
    have hb : 8*k*cost (8*k+4) ≤ M := by omega
    linarith only [Nat.mul_le_mul_left k a,Nat.mul_le_mul_right M hb,hz,hh]
  · have hy' := z_lower y (by omega)
    have h : 8*k ≤ z y := by nlinarith
    have hh : z y*z M ≤ H x y M := by unfold H; omega
    linarith only [Nat.mul_le_mul_left k quad,Nat.mul_le_mul_left k hz,
      Nat.mul_le_mul_right (z M) h,hh]

/-- Explicit geometric inputs. The bipartite bound is only needed from M = 4. -/
structure Inputs (x y M cr rect : ℕ) : Prop where
  xy : x ≤ y
  ym : y ≤ M
  upper : rect ≤ H x y M
  ordinary : cr ≤ rect
  copies : ∀ l m n, Reorder x y M l m n → Ordered l m n →
    ∃ w : Six, w.total = cr ∧ (H (2*l) (2*m) (2*n):ℤ) ≤ (w.all l m n 2).total
  bip : 4 ≤ M → z (x+y)*z (2*(M/2)) ≤ cr

theorem all_parities {x y M cr rect : ℕ} (h : Inputs x y M cr rect) :
    (∃ l m n, Reorder x y M l m n ∧ Ordered l m n ∧
      16*(H x y M:ℤ) ≤ 16*(cr:ℤ)+loss16 l m n ∧ loss16 l m n ≤ 16*(M:ℤ)^2) ∧
    H x y M ≤ cr + M^2 ∧ cr ≤ rect ∧ rect ≤ H x y M := by
  obtain ⟨l,m,n,p,o⟩ := exists_ordered h.xy h.ym
  obtain ⟨w,hw,b⟩ := h.copies l m n p o
  have c := correction w o b
  rw [reorder_H p,hw] at c
  have d : loss16 l m n ≤ 16*(M:ℤ)^2 := by
    have a := h.xy.trans h.ym
    have u := h.ym
    rcases p with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
      ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;> apply loss_upper <;> omega
  refine ⟨⟨l,m,n,p,o,c,d⟩,?_,h.ordinary,h.upper⟩
  have e : (H x y M:ℤ) ≤ cr + (M:ℤ)^2 := by linarith only [c,d]
  exact_mod_cast e

theorem ratio {ι : Type*} {f : Filter ι} (M target w : ι → ℕ)
    (grow : Tendsto M f atTop) (hp : ∀ᶠ i in f, 0 < target i)
    (bounds : ∀ k, ∀ᶠ i in f, cutoff k ≤ M i →
      k*target i ≤ k*w i + target i ∧ w i ≤ target i) :
    Tendsto (fun i => (w i : ℝ)/target i) f (nhds 1) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  have he : 1 < (k:ℝ)*ε := (div_lt_iff₀ hε).mp hk
  have hk0 : 0 < (k:ℝ) := lt_trans (by positivity) hk
  filter_upwards [hp,bounds k,grow.eventually (eventually_ge_atTop (cutoff k))] with i hi b hm
  obtain ⟨a,u⟩ := b hm
  have a' : (k:ℝ)*target i ≤ k*(w i:ℝ)+target i := by exact_mod_cast a
  have u' : (w i:ℝ) ≤ target i := by exact_mod_cast u
  have p : 0 < (target i:ℝ) := by exact_mod_cast hi
  rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add,
    lt_div_iff₀ p, div_lt_iff₀ p]
  constructor
  · apply lt_of_mul_lt_mul_left _ hk0.le
    linarith only [a',mul_lt_mul_of_pos_right he p]
  · linarith only [u',mul_pos hε p]

theorem both_ratios {ι : Type*} {f : Filter ι} (x y M cr rect : ι → ℕ)
    (grow : Tendsto M f atTop) (hp : ∀ᶠ i in f, 0 < H (x i) (y i) (M i))
    (h : ∀ᶠ i in f, Inputs (x i) (y i) (M i) (cr i) (rect i)) :
    Tendsto (fun i => (cr i:ℝ)/H (x i) (y i) (M i)) f (nhds 1) ∧
    Tendsto (fun i => (rect i:ℝ)/H (x i) (y i) (M i)) f (nhds 1) := by
  constructor <;> apply ratio M _ _ grow hp <;> intro k <;>
    filter_upwards [h,hp] with i hi pi <;> intro big
  · exact ⟨uniform_bound k hi.xy hi.ym pi big (all_parities hi).2.1
      (hi.bip (by unfold cutoff at big; omega)),hi.ordinary.trans hi.upper⟩
  · exact ⟨uniform_bound k hi.xy hi.ym pi big
      ((all_parities hi).2.1.trans (Nat.add_le_add_right hi.ordinary _))
      ((hi.bip (by unfold cutoff at big; omega)).trans hi.ordinary),hi.upper⟩

#print axioms all_parities
#print axioms uniform_bound
#print axioms both_ratios
end Harborth.Even47.Parity

namespace Harborth.Even47.Parity
open Harborth.MainConjecture

/-- The required part of L5.2 for good-drawing counts, including cyclic relabelling.
Only triples in the domain of Good need to admit copies. -/
def LocalCopy (Good : ℕ → ℕ → ℕ → Six → Prop) : Prop :=
  ∀ l m n w t, Good l m n w → 1 ≤ t → Good (t*n) l m (w.copy l m n t)

theorem copy_all {Good : ℕ → ℕ → ℕ → Six → Prop} (localCopy : LocalCopy Good)
    {l m n t : ℕ} {w : Six} (hw : Good l m n w) (ht : 1 ≤ t) :
    Good (t*l) (t*m) (t*n) (w.all l m n t) :=
  localCopy _ _ _ _ _ (localCopy _ _ _ _ _ (localCopy _ _ _ _ _ hw ht) ht) ht

theorem inputs_of_even {Good : ℕ → ℕ → ℕ → Six → Prop} (localCopy : LocalCopy Good)
    (even : ∀ l m n w, Good (2*l) (2*m) (2*n) w → (H (2*l) (2*m) (2*n):ℤ) ≤ w.total)
    {x y M cr rect : ℕ} (xy : x ≤ y) (ym : y ≤ M)
    (minimum : ∀ l m n, Reorder x y M l m n → ∃ w, Good l m n w ∧ w.total = cr)
    (upper : rect ≤ H x y M) (ordinary : cr ≤ rect)
    (bip : 4 ≤ M → z (x+y)*z (2*(M/2)) ≤ cr) : Inputs x y M cr rect := by
  refine ⟨xy,ym,upper,ordinary,?_,bip⟩
  intro l m n p _
  obtain ⟨w,hw,e⟩ := minimum l m n p
  exact ⟨w,e,even _ _ _ _ (copy_all localCopy hw (by decide : 1 ≤ 2))⟩

/-- R12.1. No choice of a positive further copy factor improves the inequality. -/
theorem further_iff (w : Six) {l m n t : ℕ} (ord : Ordered l m n) (ht : 1 ≤ t) :
    (H (t*(2*l)) (t*(2*m)) (t*(2*n)):ℤ) ≤
      ((w.all l m n 2).all (2*l) (2*m) (2*n) t).total ↔
      16*(H l m n:ℤ) ≤ 16*w.total + loss16 l m n := by
  have p : 0 < (t:ℤ)^4 := pow_pos (by omega) _
  rw [← sub_nonneg, further_copies w ord t, mul_nonneg_iff_of_pos_left p]
  constructor <;> intro h <;> linarith only [h]

#print axioms inputs_of_even
#print axioms further_iff
end Harborth.Even47.Parity
