import EightDefs
import SevenColumnSquare
import EvenStageDivide

namespace Harborth.EvenStage.Eight
open Harborth.PoleCoefficients OrderOne.Shift Finset
noncomputable section
variable {K : Type} [Field K] {m : ℕ} {D : Data K (2*m+1) 8} {J : Arr K m}

lemma Fits.pairs (F : Fits D J) (M : Submodule K (Func K))
    (ok : ∀ i j k l, J i j k l ≠ 0 →
      mono i.val k.val j.val l.val + mono j.val l.val i.val k.val ∈ M) :
    eval J ∈ M := by
  let b (i j : I 5) (k l : I (m+1)) :=
    if i < j ∨ (i=j ∧ k<l) then J i j k l else 0
  have e (i j k l) : b i j k l + b j i l k = J i j k l := by
    rcases lt_trichotomy i j with h|h|h
    · simp [b,h,h.ne,h.ne',h.not_gt]
    · subst j
      rcases lt_trichotomy k l with g|g|g
      · simp [b,g,g.not_gt]
      · subst l; simp [b,F.alt.2]
      · simpa [b,g,g.not_gt] using F.alt.1 i i l k
    · simpa [b,h,h.ne,h.ne',h.not_gt] using F.alt.1 j i l k
  have repr : eval J = ∑ i, ∑ j, ∑ k, ∑ l, b i j k l •
      (mono i.val k.val j.val l.val + mono j.val l.val i.val k.val : Func K) := by
    funext u s v y
    simp only [eval,OrderOne.Shift.val,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.add_apply,mul_add,sum_add_distrib]
    rw [sum_comm (f := fun i j => ∑ k, ∑ l, b i j k l * mono j.val l.val i.val k.val u s v y)]
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [sum_add_distrib]
    rw [sum_comm (f := fun k l => b j i k l * mono i.val l.val j.val k.val u s v y)]
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [← e i j k l]
    unfold mono; ring
  rw [repr]
  refine M.sum_mem fun i _ => M.sum_mem fun j _ => M.sum_mem fun k _ => M.sum_mem fun l _ => ?_
  by_cases z : J i j k l = 0
  · simp [b,z]
  exact M.smul_mem _ (ok i j k l z)

def wide (m : ℕ) : Submodule K (Func K) :=
  Submodule.span K {W | ∃ f e g h, Cap m f g e h ∧ f ≤ 5 ∧ g ≤ 5 ∧ e ≤ m+1 ∧ h ≤ m+1 ∧
    W = mono f e g h + mono g h f e}

lemma Fits.wide_mem (F : Fits D J) : eval J ∈ wide m := by
  apply F.pairs
  intro i j k l ne
  apply Submodule.subset_span
  exact ⟨_,_,_,_,F.cap i j k l ne,Nat.le_of_lt_succ i.isLt,Nat.le_of_lt_succ j.isLt,
    Nat.le_of_lt_succ k.isLt,Nat.le_of_lt_succ l.isLt,rfl⟩

variable [CharP K 2]

lemma Fits.quotient (F : Fits D J) (u : K) :
    Tri.Quot (2*m+1) (m+1) (fun x y => eval J u x u y) := by
  have mem := F.wide_mem
  generalize eval J = W at *
  induction mem using Submodule.span_induction with
  | mem M hM =>
    obtain ⟨f,e,g,h,c,_,_,he,hh,rfl⟩ := hM
    unfold Cap at c
    have pair : Tri.Quot (2*m+1) (m+1) (fun x y : K => x^e*y^h+x^h*y^e) := by
      rcases le_total h e with a|a
      · exact Tri.quot_basis e h a he (by omega)
      convert Tri.quot_basis (K:=K) (n:=2*m+1) h e a hh (by omega) using 1
      funext x y; exact add_comm _ _
    convert pair.scale (u^f*u^g) using 1
    funext x y; simp only [Pi.add_apply,mono]; ring
  | zero => exact Tri.quot_zero
  | add _ _ _ _ ih jh => exact ih.add jh
  | smul c _ _ ih => exact ih.scale c

#print axioms Fits.quotient
end
end Harborth.EvenStage.Eight
