import TwoEven47Unique
import TwoEven47Recover

/-! The P system after setting the grid nodes equal to the labels.
An order k+1 by k polynomial vanishing at all 2k diagonal points
is a multiple of x+s with quotient of order k by k−1. -/
namespace Harborth.ThreeOdd47.PDiv
open Finset Module LinearMap
open Harborth.Even47 (A BoxIndex)
open Harborth.TwoEven47 (recover)
noncomputable section
variable {Z : Type} [Field Z] {k : ℕ}
abbrev Rect (k : ℕ) := Fin (k+1) × Fin k

def rx (hk : 2 ≤ k) (i : BoxIndex k) : Rect k :=
  (⟨i.1.val+1,by omega⟩,⟨i.2.val,by omega⟩)
def ry (hk : 2 ≤ k) (i : BoxIndex k) : Rect k :=
  (⟨i.1.val,by omega⟩,⟨i.2.val+1,by omega⟩)

variable (hk : 2 ≤ k)
def raise (Z : Type) [Field Z] (hk : 2 ≤ k) : (BoxIndex k → Z) →ₗ[Z] (Rect k → Z) where
  toFun f := ∑ i, (Pi.single (rx hk i) (f i) + Pi.single (ry hk i) (f i))
  map_add' := by
    intro f g
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply,Pi.single_add]; abel
  map_smul' := by
    intro c f
    funext z
    simp [Finset.sum_apply,Pi.single_apply,mul_sum,mul_add,mul_ite]

theorem inject : Function.Injective (raise Z hk) := by
  classical
  apply (injective_iff_map_eq_zero _).mpr
  intro f z
  by_contra nz
  let V := univ.filter (fun i => f i ≠ 0)
  obtain ⟨i,hi,mini⟩ := exists_min_image V (fun i => i.1.val) (by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp nz
    exact ⟨i,mem_filter.mpr ⟨mem_univ i,hi⟩⟩)
  have h := congrFun z (ry hk i)
  simp only [raise,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.add_apply,
    Pi.single_apply,Pi.zero_apply] at h
  have nx (j : BoxIndex k) : (if ry hk i = rx hk j then f j else 0) = 0 := by
    split
    · next e =>
      by_contra h
      have t := mini j (mem_filter.mpr ⟨mem_univ j,h⟩)
      have q := congrArg (fun s : Rect k => s.1.val) e
      change i.1.val = j.1.val+1 at q
      omega
    · rfl
  have hy : Function.Injective (ry hk) := by
    rintro ⟨i,j⟩ ⟨s,t⟩ e
    simp [ry,Fin.ext_iff] at e
    exact Prod.ext (Fin.ext e.1) (Fin.ext e.2)
  simp only [nx,zero_add,hy.eq_iff,sum_ite_eq,mem_univ,if_true] at h
  exact (mem_filter.mp hi).2 h

def collapse (i : Rect k) : A k := ⟨i.1.val + i.2.val,by omega⟩
def trace (Z : Type) [Field Z] (k : ℕ) : (Rect k → Z) →ₗ[Z] (A k → Z) where
  toFun f := ∑ i, Pi.single (collapse i) (f i)
  map_add' := by intros; simp [Pi.single_add,sum_add_distrib]
  map_smul' := by intros; funext z; simp [Finset.sum_apply,Pi.single_apply,mul_sum,mul_ite]

theorem trace_single (i : Rect k) (x : Z) :
    trace Z k (Pi.single i x) = Pi.single (collapse i) x := by
  change ∑ r : Rect k, (Pi.single (collapse r) ((Pi.single i x : Rect k → Z) r) : A k → Z) = _
  rw [sum_eq_single i]
  · simp
  · intro r _ h
    simp [Pi.single_eq_of_ne h]
  · simp

theorem trace_surj : Function.Surjective (trace Z k) := by
  have hc : Function.Surjective (collapse (k:=k)) := by
    intro t
    refine ⟨(⟨min t.val k,by omega⟩,⟨t.val-k,by omega⟩),?_⟩
    apply Fin.ext
    simp only [collapse]
    omega
  choose v hv using hc
  intro g
  refine ⟨∑ r, Pi.single (v r) (g r),?_⟩
  simp only [map_sum,trace_single,hv]
  funext r
  simp [Finset.sum_apply,Pi.single_apply]

variable [CharP Z 2]
theorem division : ker (trace Z k) = LinearMap.range (raise Z hk) := by
  symm
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨f,rfl⟩
    apply mem_ker.mpr
    simp only [raise,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_add,trace_single]
    refine sum_eq_zero fun i _ => ?_
    have e : collapse (rx hk i) = collapse (ry hk i) := by
      apply Fin.ext
      simp only [collapse,rx,ry]
      omega
    rw [e]
    funext r
    rw [Pi.add_apply,CharTwo.add_self_eq_zero,Pi.zero_apply]
  · rw [finrank_range_of_inj (inject hk)]
    have t := (trace Z k).finrank_range_add_finrank_ker
    rw [range_eq_top.mpr trace_surj,finrank_top,finrank_pi,finrank_pi] at t
    rw [finrank_pi]
    have e : Fintype.card (A k) + Fintype.card (BoxIndex k) = Fintype.card (Rect k) := by
      simp only [A,BoxIndex,Rect,Fintype.card_prod,Fintype.card_fin]
      obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [show 2+m-1+1=2+m by omega,show 2+m-2+1=m+1 by omega]
      ring
    exact le_of_eq (Nat.add_left_cancel (t.trans e.symm))

#print axioms division
end
end Harborth.ThreeOdd47.PDiv
