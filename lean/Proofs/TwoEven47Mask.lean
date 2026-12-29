import TwoEven47Restrict
import Even47CubeMoment

namespace Harborth.TwoEven47
open Harborth.Ribbon Even47 Finset Harborth.BasePaper.Pencil Harborth.Upper
noncomputable section
variable {a d n : ℕ}
abbrev Ed (a d n : ℕ) := Edge (2*a) (2*d) n
variable (B : Table a d n) (b c : Fin n)

def tri (p : A a) (q : A d) : Fin 3 → Ed a d n :=
  ![.inl (p,q),starC b (.inl p),starC b (.inr q)]
def rect (r t : T a d) : Fin 4 → Ed a d n :=
  ![starC c r,starC b r,starC c t,starC b t]

theorem tri_cycle (p : A a) (q : A d) : Closed (tri b p q) 1 := by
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

theorem mask_change (p : A a) (q : A d) (r t : T a d) :
    changeBit B b c (.inl (p,q)) r =
      changeBit B b c (.inl (p,q)) t +
      changeStar B b c (.inl p) r t + changeStar B b c (.inr q) r t := by
  have u := pair_cycle B (tri_cycle b p q) (rect_cycle b c r t)
  simp [Fin.sum_univ_succ,tri,rect] at u
  unfold changeStar changeBit
  rw [← sub_eq_zero,CharTwo.sub_eq_add]
  exact Eq.trans (by ac_rfl) u

#print axioms mask_change
end
end Harborth.TwoEven47
