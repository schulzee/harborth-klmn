import Even47KeysHorizontal
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i m c p q e g h : ℕ} {D : B1 a d} {J Q : Slot a d}
set_option maxHeartbeats 1300000
variable {U : ℕ → Slot a d} {j : ℕ} {ha : 0 < a}
open Harborth.EvenStage.General

theorem column_tailCap {z : Powers} (hz : tailCap a d z) (m : ℕ) :
    columnPart (a:=a) (d:=d) z m ∈ spanOf (tailCap a d) := by
  by_cases h : m ≤ z.u
  · have eq : columnPart (a:=a) (d:=d) z m =
        ∑ w ∈ range (z.u-m+1), series (K a d) m w •
          mono ⟨z.u-m-w,z.s,z.v+w,z.y⟩ := by
      funext k r b t
      simp only [columnPart,atomPart,h,if_true,polyPart,sum_mul,Finset.sum_apply,Pi.smul_apply,
        smul_eq_mul,mono,pow_add]
      apply sum_congr rfl; intro w _
      ring
    rw [eq]
    apply Submodule.sum_mem; intro w hw
    apply Submodule.smul_mem
    apply mon_mem; simp only [mem_range,tailCap,colCap] at *; omega
  · have eq : columnPart (a:=a) (d:=d) z m = 0 := by
      funext k r b t; simp [columnPart,atomPart,h]
    rw [eq]; exact Submodule.zero_mem _

theorem tower_tailCap (sh : Shape i J) (tw : Tower J U) (m : ℕ) :
    U m ∈ spanOf (tailCap a d) := by
  let f := fun z => decode a d z J
  have cap (z) (hz : z ∈ terms a d i) : colCap d z := (mem_terms.mp hz).1
  rw [tw.unique (parts_tower (terms a d i) f cap (restore sh.box).symm)]
  apply Submodule.sum_mem;intro z hz
  by_cases h : f z = 0
  · rw [h,zero_smul]; exact Submodule.zero_mem _
  apply Submodule.smul_mem
  apply column_tailCap
  have ne : slice J z.u z.v z.s z.y ≠ 0 := h
  have t := sh.caps z.u z.v
  have bds := t.bounds ne
  refine ⟨cap _ hz,by omega,by omega,?_⟩
  intro hi
  by_contra! hu
  obtain ⟨c,_,_,_,w⟩ := t.high ne (by decide : 0 < 1) hu
  have := w.aCap;omega

theorem tailCap.total {z : Powers} (h : tailCap a d z) : totalBox a d 0 z :=
  ⟨h.1,h.2.1⟩

#print axioms tower_tailCap
end
end Harborth.Even47.Ordered
