import TenFirstPad
import TenFirstStrip

/-! §11. The first column factor and the quotient's support. -/
namespace Harborth.EvenStage.Ten
open Harborth.BasePaper.Spoke
noncomputable section
variable {K : Type} [Field K]

theorem first_divide [Infinite K] [CharP K 2] {D : Data K 9 10} {J : Arr K}
    (F : Fits D J)
    (low : ∀ i j k l, J i j k l ≠ 0 → 4 ≤ k.val → i.val ≤ 4)
    (zero : ∀ i s y, eval J (D.u i) s (D.u i) y = 0) :
    ∃ B : Arr K, (∀ u s v y, eval J u s v y = (u-v)*eval B u s v y) ∧
      (∀ i j k l, B i j k l = B j i l k) ∧
      (∀ i j k l, B i j k l ≠ 0 → i.val ≤ 5 ∧ j.val ≤ 5 ∧ i.val+j.val ≤ 7 ∧
        k.val+l.val ≤ 6 ∧ i.val+l.val ≤ 5 ∧ k.val+j.val ≤ 5) ∧
      (∀ i j k l, B i j k l ≠ 0 → 4 ≤ k.val → i.val ≤ 3) := by
  have c (e h : Fin 6) : ∃ B : Extract.Slice K 6,
      Extract.Step (Extract.swap (m:=7) (n:=6) J e h) B := by
    apply Extract.divide _ D.hu (by decide)
    · intro i j nz
      have := (F.cap i j e h nz).1
      omega
    intro i
    refine Extract.both D.hx (by decide : 6 ≤ 9)
      (A:=fun e h => Extract.at2 (Extract.swap (m:=7) (n:=6) J e h) (D.u i) (D.u i)) ?_ e h
    intro p q
    rw [← Extract.cols,← eval_extract,zero]
  choose C step using c
  let B := pad (Extract.swap C)
  have eq (u s v y) : eval J u s v y = (u-v)*eval B u s v y := by
    rw [eval_extract,Extract.col_step (A:=J) (B:=C) step,CharTwo.sub_eq_add,eval_pad]
  refine ⟨B,eq,quotient_symm F.alt.1 eq,?_,?_⟩
  · intro i j k l nz
    unfold B pad at nz
    split at nz
    · rename_i b
      obtain ⟨⟨p,q,hp,ep,zp⟩,⟨x,y,hy,ey,zy⟩⟩ :=
        (step k l).reach (i:=⟨i,b.1⟩) (j:=⟨j,b.2⟩) nz
      have cp := F.cap p q k l zp
      have cy := F.cap x y k l zy
      unfold Cap at cp cy
      simp only at hp ep hy ey
      omega
    exact (nz rfl).elim
  intro i j k l nz high
  unfold B pad at nz
  split at nz
  · rename_i b
    obtain ⟨p,q,hp,_,zp⟩ := ((step k l).reach (i:=⟨i,b.1⟩) (j:=⟨j,b.2⟩) nz).1
    have := low p q k l zp high
    simp only at hp
    omega
  exact (nz rfl).elim

#print axioms first_divide
end
end Harborth.EvenStage.Ten
