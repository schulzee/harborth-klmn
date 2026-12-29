import ThreeOdd47Grid
import TwoEven47Restrict
import Even47CubeMoment

/-! Hub-independence for rectangular odd-grid tests. The row and column
bounds need only be complementary. -/
namespace Harborth.ThreeOdd47.Mixed
open Finset Harborth.BasePaper.Pencil Harborth.Upper
open Harborth.Even47 (F weight power)
open Harborth.TwoEven47 (Closed pad_cycle pad_sum)
noncomputable section
variable {a d n : ℕ}
abbrev Ed (a d n : ℕ) := Edge (2*a+1) (2*d+1) n
variable (B : B1 a d n) (b c : Fin n)
def tri (p : O a) (q : O d) : Fin 3 → Ed a d n :=
  ![.inl (p,q),starC b (.inl p),starC b (.inr q)]
def rect (r t : T a d) : Fin 4 → Ed a d n :=
  ![starC c r,starC b r,starC c t,starC b t]

theorem tri_cycle (p : O a) (q : O d) : Closed (tri b p q) 1 := by
  intro f
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Pi.one_apply,one_mul,
    tri,Matrix.cons_val_zero,Matrix.cons_val_succ,starC,Sum.elim_inl,Sum.elim_inr,
    BasePaper.PL.first,BasePaper.PL.lastV,Upper.ends]
  ring_nf <;> simp [show (2:F) = 0 by decide]

theorem rect_cycle (r t : T a d) : Closed (rect b c r t) 1 := by
  intro f
  cases r <;> cases t <;>
    simp [Fin.sum_univ_succ,rect,starC,BasePaper.PL.first,BasePaper.PL.lastV,Upper.ends] <;> ring_nf <;> simp [show (2:F) = 0 by decide]

def entry (e f : Ed a d n) : K a d := algebraMap F (K a d) (B.bit e f)

theorem pair_cycle {ι κ : Type} [Fintype ι] [Fintype κ]
    {e : ι → Ed a d n} {f : κ → Ed a d n} (h : Closed e 1) (g : Closed f 1) :
    ∑ i, ∑ j, entry B (e i) (f j) = 0 := by
  have u := B.products _ _ (pad_cycle _ h) (pad_cycle _ g)
  have bits : ∀ z : F, ZMod.castHom (dvd_refl 2) F z = z := by
    intro z
    rcases (show ∀ z : F, z = 0 ∨ z = 1 by decide) z with l|l <;> simp [l]
  simp_rw [bits,mul_assoc,← mul_sum,pad_sum,Pi.one_apply,one_mul] at u
  simpa only [map_sum,map_zero,entry] using congrArg (algebraMap F (K a d)) u

def changeBit (e : Ed a d n) (r : T a d) :=
  entry B e (starC c r) + entry B e (starC b r)
def changeStar (z r t : T a d) :=
  changeBit B b c (starC b z) r + changeBit B b c (starC b z) t

theorem mask_change (p : O a) (q : O d) (r t : T a d) :
    changeBit B b c (.inl (p,q)) r =
      changeBit B b c (.inl (p,q)) t +
      changeStar B b c (.inl p) r t + changeStar B b c (.inr q) r t := by
  have u := pair_cycle B (tri_cycle b p q) (rect_cycle b c r t)
  simp [Fin.sum_univ_succ,tri,rect] at u
  unfold changeStar changeBit
  rw [← sub_eq_zero,CharTwo.sub_eq_add]
  exact Eq.trans (by ac_rfl) u

theorem mask_sum (B : B1 a d n) (b c : Fin n) (t : T a d)
    (X : O a → K a d) (Y : O d → K a d) (Z : T a d → K a d)
    (hx : ∑ p, X p = 0) (hy : ∑ q, Y q = 0) (hz : ∑ r, Z r = 0) :
    ∑ p, ∑ q, ∑ r, X p * Y q * Z r * changeBit B b c (.inl (p,q)) r = 0 := by
  conv_lhs =>
    enter [2,p,2,q,2,r,2]
    rw [mask_change B b c p q r t]
  simp only [mul_add,sum_add_distrib]
  have h₁ (p : O a) (q : O d) :
      ∑ r, X p * Y q * Z r * changeBit B b c (.inl (p,q)) t = 0 := by
    rw [← sum_mul,← mul_sum,hz,mul_zero,zero_mul]
  have h₂ (p : O a) : ∑ q, ∑ r, X p * Y q * Z r * changeStar B b c (.inl p) r t = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro r _
    rw [← sum_mul,← sum_mul,← mul_sum,hy,mul_zero,zero_mul,zero_mul]
  simp only [h₁,h₂,sum_const_zero,zero_add]
  rw [sum_comm]
  apply sum_eq_zero
  intro q _
  rw [sum_comm]
  apply sum_eq_zero
  intro r _
  rw [← sum_mul,← sum_mul,← sum_mul,hx,zero_mul,zero_mul,zero_mul]

theorem low_power {ι : Type} [Fintype ι] [DecidableEq ι] {x : ι → K a d}
    (hx : Function.Injective x) {m : ℕ} (hm : m+1 < Fintype.card ι) :
    ∑ i, weight x i * x i ^ m = 0 := by
  rw [power hx m (by omega),if_neg hm.ne]


theorem hub_test (l m L M : ℕ) (hl : l+L ≤ 2*a+1) (hm : m+M ≤ 2*d+1) :
    test B c l m L M = test B b l m L M := by
  ext g f
  let X (p : O a) := weight (x (h:=d)) p * x p ^ (f.1.val+g.1.val)
  let Y (q : O d) := weight (y (a:=a)) q * y q ^ (f.2.1.val+g.2.1.val)
  let Z (r : T a d) := weight lam r * lam r ^ (f.2.2.val+g.2.2.val)
  have hx : ∑ p, X p = 0 :=
    low_power xin (m:=f.1.val+g.1.val) (by simp [O]; omega)
  have hy : ∑ q, Y q = 0 :=
    low_power yin (m:=f.2.1.val+g.2.1.val) (by simp [O]; omega)
  have hz : ∑ r, Z r = 0 :=
    low_power lin (m:=f.2.2.val+g.2.2.val) (by simp [O,T]; omega)
  let t : T a d := .inl ⟨0,by omega⟩
  rw [← sub_eq_zero,CharTwo.sub_eq_add]
  refine Eq.trans ?_ (mask_sum B b c t X Y Z hx hy hz)
  simp only [test,Matrix.of_apply,← sum_add_distrib]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun r _ => ?_
  unfold X Y Z changeBit entry mask
  ring

#print axioms hub_test
end
end Harborth.ThreeOdd47.Mixed
