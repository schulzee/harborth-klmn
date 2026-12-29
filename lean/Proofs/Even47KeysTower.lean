import Even47KeysPositive
import EvenScalarHigherDivision
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Harborth.EvenStage.General
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J : Slot a d}
set_option maxHeartbeats 1300000

def columnPart (e : Powers) (m : ℕ) : Slot a d :=
  fun i p q r => atomPart m e.u (u i) (u q) * s p ^ e.s * u q ^ e.v * s r ^ e.y

theorem columnPart_zero (e : Powers) : columnPart (a:=a) (d:=d) e 0 = mono e := by
  funext i p q r
  simp only [columnPart,mono,atomPart,Nat.zero_le,if_true,Nat.sub_zero,polyPart]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
  · simp [series_zero]
  · intro w _ ne; simp [series,ne]

theorem columnPart_div (e : Powers) (m : ℕ) :
    columnPart e m = zSlot a d * columnPart e (m+1) + remainder (columnPart e m) := by
  funext i p q r
  simp only [Pi.mul_apply,Pi.add_apply,columnPart,zSlot,remainder]
  rw [atom_div m e.u (u i)]
  ring

theorem columnPart_cap {e : Powers} (he : colCap d e) (m : ℕ) :
    columnPart (a:=a) (d:=d) e m ∈ spanOf (colCap d) := by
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
    apply mon_mem; simp only [mem_range,colCap] at *; omega
  · have eq : columnPart (a:=a) (d:=d) e m = 0 := by
      funext i p q r; simp [columnPart,atomPart,h]
    rw [eq]; exact Submodule.zero_mem _

structure Tower (J : Slot a d) (U : ℕ → Slot a d) : Prop where
  start : U 0 = J
  cap : ∀ m, U m ∈ spanOf (colCap d)
  div : ∀ m, U m = zSlot a d * U (m+1) + remainder (U m)

theorem tower_exists (h : J ∈ spanOf (safe a d)) : ∃ U, Tower J U := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨e,he,rfl⟩ := hx
    exact ⟨columnPart e,columnPart_zero e,columnPart_cap he.1,columnPart_div e⟩
  | zero =>
    refine ⟨fun _ => 0,rfl,fun _ => Submodule.zero_mem _,?_⟩
    intro m; funext i p q r; simp [remainder]
  | add x y _ _ hx hy =>
    obtain ⟨U,hu⟩ := hx
    obtain ⟨V,hv⟩ := hy
    refine ⟨fun m => U m + V m,by rw [hu.start,hv.start],
      fun m => Submodule.add_mem _ (hu.cap m) (hv.cap m),?_⟩
    intro m
    conv_lhs => rw [hu.div m,hv.div m]
    rw [mul_add,add_add_add_comm]; rfl
  | smul c x _ hx =>
    obtain ⟨U,hu⟩ := hx
    refine ⟨fun m => c • U m,by rw [hu.start],fun m => Submodule.smul_mem _ _ (hu.cap m),?_⟩
    intro m
    conv_lhs => rw [hu.div m]
    rw [smul_add,mul_smul_comm]; rfl

#print axioms tower_exists
end
end Harborth.Even47.Ordered
