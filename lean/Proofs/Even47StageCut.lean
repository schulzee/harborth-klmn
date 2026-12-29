import Even47StageCancel
import Even47KeysDiag
import EvenScalarHigherDivision
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Harborth.EvenStage.General
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J : Slot a d}
set_option maxHeartbeats 1300000

def cut (a d m : ℕ) (e : Powers) := colCap d e ∧ e.u+m+2 ≤ d+min a d

theorem columnPart_cut {e : Powers} {i : ℕ} (he : stageBox a d i e) (m : ℕ) :
    columnPart (a:=a) (d:=d) e m ∈ spanOf (cut a d m) := by
  by_cases h : m ≤ e.u
  · have eq : columnPart (a:=a) (d:=d) e m =
        ∑ w ∈ range (e.u-m+1), series (K a d) m w •
          mono ⟨e.u-m-w,e.s,e.v+w,e.y⟩ := by
      funext i p q r
      simp only [columnPart,atomPart,h,if_true,polyPart,sum_mul,Finset.sum_apply,Pi.smul_apply,
        smul_eq_mul,mono,pow_add]
      apply sum_congr rfl; intro w _
      ring
    rw [eq]
    apply Submodule.sum_mem; intro w hw
    apply Submodule.smul_mem
    apply mon_mem; simp only [mem_range,cut,colCap,stageBox,totalBox] at *; omega
  · have eq : columnPart (a:=a) (d:=d) e m = 0 := by
      funext i p q r; simp [columnPart,atomPart,h]
    rw [eq]; exact Submodule.zero_mem _

theorem cut_exists {i : ℕ} (h : J ∈ spanOf (stageBox a d i)) : ∃ U : ℕ → Slot a d, U 0 = J ∧ (∀ m, U m ∈ spanOf (cut a d m)) ∧ ∀ m, U m = zSlot a d * U (m+1) + remainder (U m) := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e,he,rfl⟩ := hx
    exact ⟨columnPart e,columnPart_zero e,columnPart_cut he,columnPart_div e⟩
  | zero =>
    refine ⟨fun _ => 0,rfl,fun _ => Submodule.zero_mem _,?_⟩
    intro m; funext i p q r; simp [remainder]
  | add x y _ _ hx hy =>
    obtain ⟨U,hu⟩ := hx
    obtain ⟨V,hv⟩ := hy
    refine ⟨fun m => U m + V m,by simp only [hu.1,hv.1],
      fun m => Submodule.add_mem _ (hu.2.1 m) (hv.2.1 m),?_⟩
    intro m
    dsimp only
    conv_lhs => rw [hu.2.2 m,hv.2.2 m]
    rw [mul_add,add_add_add_comm]; rfl
  | smul c x _ hx =>
    obtain ⟨U,hu⟩ := hx
    refine ⟨fun m => c • U m,by simp only [hu.1],fun m => Submodule.smul_mem _ _ (hu.2.1 m),?_⟩
    intro m
    dsimp only
    conv_lhs => rw [hu.2.2 m]
    rw [smul_add,mul_smul_comm]; rfl

#print axioms cut_exists
end
end Harborth.Even47.Ordered
