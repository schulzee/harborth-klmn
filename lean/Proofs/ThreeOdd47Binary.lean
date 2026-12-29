import ThreeOdd47Potential

/-! An incidence correction normalizes the diagonal while fixing every
independent entry. Products of cycles remain zero. -/
namespace Harborth.ThreeOdd47
open Harborth.Upper Harborth.TripArc Harborth.BasePaper.Pencil
open Harborth.Even47 (F)
open Harborth.Ribbon Harborth.BasePaper Finset
open scoped Classical
noncomputable section
variable {l m n : ℕ}
variable (φ : V l m n → F)

def link (v w : V l m n) := if w = v then φ v else 0
theorem link_symm (v w : V l m n) : link φ v w = link φ w v := by
  by_cases h : v = w
  · rw [h]
  · simp [link,h,Ne.symm h]

def correction (e f : Edge l m n) :=
  (link φ (PL.first e) (PL.first f) + link φ (PL.first e) (PL.lastV f)) +
  (link φ (PL.lastV e) (PL.first f) + link φ (PL.lastV e) (PL.lastV f))

theorem correction_symm (e f : Edge l m n) : correction φ e f = correction φ f e := by
  unfold correction
  rw [link_symm φ (PL.first e) (PL.first f),link_symm φ (PL.first e) (PL.lastV f),
      link_symm φ (PL.lastV e) (PL.first f),link_symm φ (PL.lastV e) (PL.lastV f)]
  ring

theorem correction_diag (e : Edge l m n) :
    correction φ e e = φ (PL.first e) + φ (PL.lastV e) := by
  have n : PL.first e ≠ PL.lastV e := fun h => edge_color e (congrArg color h)
  simp only [correction,link,if_true,if_neg n,if_neg n.symm,add_zero,zero_add]

theorem correction_free {e f : Edge l m n} (sep : Separate e f) :
    correction φ e f = 0 := by
  simp [correction,link,PL.first,PL.lastV,sep.1.symm,sep.2.1.symm,sep.2.2.1.symm,sep.2.2.2.symm]

theorem correction_cycle (y : Edge l m n → F) (hy : cycle PL.first PL.lastV y)
    (e : Edge l m n) : ∑ f, y f * correction φ e f = 0 := by
  have s (v : V l m n) :
      ∑ f, y f * (link φ v (PL.first f) + link φ v (PL.lastV f)) = 0 := by
    simpa only [link,mul_add,mul_ite,mul_zero,sum_add_distrib,add_mul,sum_mul,ite_mul,zero_mul]
      using congrArg (· * φ v) (hy v)
  simp only [correction,mul_add (y _) (_ + _) (_ + _),sum_add_distrib,s,zero_add]

variable (D : Stars l m n) (hl : 0 < l) (hm : 0 < m) (hn : 0 < n)

def fixed (e f : Edge l m n) := D.matrix F e f - correction (potential D ⟨0,hl⟩ ⟨0,hn⟩) e f

include hm in
theorem fixed_diag (e : Edge l m n) : fixed D hl hn e e = 1 := by
  rw [fixed,correction_diag,ends_defect D _ ⟨0,hm⟩,defect]
  ring

def binary (hl : 0 < l) (hm : 0 < m) (hn : 0 < n) : Strip.B1 F l m n where
  bit := fixed D hl hn
  diag := fixed_diag D hl hm hn
  adj := by
    intro e f ne h
    unfold fixed
    rw [correction_symm _ e f,sub_add_sub_comm,adj D e f ne h,CharTwo.add_self_eq_zero,sub_zero]
  disjoint := by
    intro e f sep
    have rev : Separate f e := ⟨sep.1.symm,sep.2.2.1.symm,sep.2.1.symm,sep.2.2.2.symm⟩
    unfold fixed
    rw [correction_symm _ e f,D.matrix_free sep,D.matrix_free rev,D.wt_symm]
  products := by
    intro x y hx hy
    have bits : ∀ z : F, ZMod.castHom (dvd_refl 2) F z = z := by decide
    simp only [bits,fixed,mul_sub,sum_sub_distrib,D.matrix_product hx hy]
    have aux (e : Edge l m n) : ∑ f, x e * y f * correction (potential D ⟨0,hl⟩ ⟨0,hn⟩) e f = 0 := by
      rw [show (∑ f, x e * y f * correction (potential D ⟨0,hl⟩ ⟨0,hn⟩) e f) =
          x e * ∑ f, y f * correction (potential D ⟨0,hl⟩ ⟨0,hn⟩) e f by simp only [mul_sum,mul_assoc],
          correction_cycle _ y hy,mul_zero]
    simp only [aux,sum_const_zero,sub_zero]

#print axioms binary
end
end Harborth.ThreeOdd47
