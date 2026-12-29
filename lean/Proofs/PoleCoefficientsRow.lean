import PoleCoefficientsStage
import ParallelSmallOddDetector

/-! The quotient in the row variables at a common column is automatic. -/
namespace Harborth.PoleCoefficients
open Harborth.EvenStage Harborth.Paper1 Harborth.Paper2 Finset
open Harborth.ParallelSmallOdd (ev ev_apply assemble_surj assemble_eval strip)
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d i L : ℕ}
    (D : Data K (2*a+1) (2*d)) {W : Func K}

lemma common_box (alt : W ∈ Alternating a d L i) (u : K) :
    ∃ P : BivPoly K a a, (∀ s y, W u s u y = ev _ s y P) ∧ ∀ s, W u s u s = 0 := by
  induction alt using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨f,e,g,h,hf,rfl⟩ := hm
    unfold Allowed Fits at hf
    let b : Fin (a+1) := ⟨e,by omega⟩
    let c : Fin (a+1) := ⟨h,by omega⟩
    refine ⟨(u^f*u^g) • (monoBiv b c + monoBiv c b),?_,?_⟩
    · intro s y
      simp only [Pi.add_apply,map_smul,map_add,smul_eq_mul,ev_apply,evalBiv_monoBiv,b,c,mono]
      ring
    · intro s
      simp only [Pi.add_apply,mono]
      rw [show u^f*s^e*u^g*s^h = u^g*s^h*u^f*s^e by ring,CharTwo.add_self_eq_zero]
  | zero => exact ⟨0,by simp⟩
  | add _ _ _ _ h k =>
    obtain ⟨P,hp,zp⟩ := h
    obtain ⟨Q,hq,zq⟩ := k
    exact ⟨P+Q,fun s y => by simp only [Pi.add_apply,hp,hq,map_add],
      fun s => by simp only [Pi.add_apply,zp,zq,add_zero]⟩
  | smul c _ _ h =>
    obtain ⟨P,hp,zp⟩ := h
    exact ⟨c • P,fun s y => by simp only [Pi.smul_apply,hp,map_smul],
      fun s => by simp only [Pi.smul_apply,zp,smul_zero]⟩

lemma row_quotient (ha : 1 ≤ a) (alt : W ∈ Alternating a d L i) :
    ∃ Q, Quotient D Q W := by
  cases a with
  | zero => omega
  | succ a =>
    have ex (j : Fin (2*d)) : ∃ Q : BivPoly K a a, ∀ s y,
        W (D.u j) s (D.u j) y = (s-y)*evalBiv Q s y := by
      obtain ⟨P,hp,zp⟩ := common_box alt (D.u j)
      obtain ⟨⟨Q,c⟩,he⟩ := assemble_surj (d:=a) D.hx P
      have z : c = 0 := strip (d:=a) D.hx (q:=Q) (by
        intro b; rw [he,← hp,zp])
      subst c
      refine ⟨Q,fun s y => ?_⟩
      rw [hp,← he,assemble_eval]
      simp
    choose Q hQ using ex
    exact ⟨Q,hQ⟩

#print axioms row_quotient
end
end Harborth.PoleCoefficients
