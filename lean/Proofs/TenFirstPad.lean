import TenDefs
import SpokeExtractDivide

namespace Harborth.EvenStage.Ten
open Harborth.BasePaper.Spoke Finset
noncomputable section
variable {K : Type} [Field K]

lemma eval_extract (J : Arr K) (u s v y : K) :
    eval J u s v y = Extract.val (m:=7) (n:=6) J u s v y := by
  unfold eval OrderOne.Shift.val Extract.val
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def pad (B : Extract.Box K 6 6) : Arr K := fun i j k l =>
  if t : i.val < 6 ∧ j.val < 6 then B ⟨i.val,t.1⟩ ⟨j.val,t.2⟩ k l else 0

lemma eval_pad (B : Extract.Box K 6 6) (u s v y : K) :
    eval (pad B) u s v y = Extract.val B u s v y := by
  rw [eval_extract]
  unfold Extract.val
  rw [Fin.sum_univ_castSucc]
  simp only [pad,Fin.val_last,lt_self_iff_false,Fin.val_castSucc,false_and,dif_neg,
    not_false_eq_true,zero_mul,sum_const_zero,add_zero]
  refine sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_castSucc]
  simp [i.isLt]

lemma quotient_symm [Infinite K] [CharP K 2] {J B : Arr K}
    (sym : ∀ i j k l, J i j k l = J j i l k)
    (eq : ∀ u s v y, eval J u s v y = (u-v)*eval B u s v y) :
    ∀ i j k l, B i j k l = B j i l k := by
  simp only [eval_extract,CharTwo.sub_eq_add] at eq
  have flip : Extract.flipBox (m:=7) (n:=6) J = J :=
    funext fun i => funext fun j => funext fun k => funext fun l => (sym i j k l).symm
  have h : B - Extract.flipBox (m:=7) (n:=6) B = 0 := by
    apply Extract.val_off
    intro u s v y uv _
    have t : Extract.val B u s v y = Extract.val (Extract.flipBox B) u s v y := by
      rw [Extract.flip_eval]
      apply mul_left_cancel₀ (Extract.add_ne uv)
      rw [← eq,add_comm u v,← eq,← Extract.flip_eval J,flip]
    simpa only [Extract.val,Pi.sub_apply,sub_mul,sum_sub_distrib] using sub_eq_zero.mpr t
  have z := sub_eq_zero.mp h
  exact fun f g e h => congrFun (congrFun (congrFun (congrFun z f) g) e) h

#print axioms quotient_symm
end
end Harborth.EvenStage.Ten
