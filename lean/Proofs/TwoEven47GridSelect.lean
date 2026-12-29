import TwoEven47GridCentral
namespace Harborth.TwoEven47.Grid
open Even47 Even47.Ordered Even47.Path Finset
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J L : Slot a d}

open Module
open Classical in
def select (a d : ℕ) (P : Powers → Prop) : Slot a d →ₗ[K a d] Slot a d :=
    ∑ e ∈ (((range (2*d) ×ˢ range (2*a) ×ˢ range (2*d) ×ˢ range (2*a)).image
      fun z => Powers.mk z.1 z.2.1 z.2.2.1 z.2.2.2).filter P),
      (decode a d e).smulRight (mono e)

open Classical in
theorem select_mono {e : Powers} (he : support a d e) (P : Powers → Prop) :
    select a d P (mono e) = if P e then mono e else 0 := by
  unfold support at he
  unfold select
  rw [LinearMap.sum_apply,sum_filter,sum_eq_single e]
  · simp only [LinearMap.smulRight_apply,decode_full (a:=a) (d:=d) _ e (by omega),if_true,one_smul]
  · intro f _ ne
    simp only [LinearMap.smulRight_apply,decode_full (a:=a) (d:=d) _ e (by omega),if_neg ne,zero_smul,ite_self]
  · intro bad
    exact False.elim (bad (mem_image.mpr ⟨(e.u,e.s,e.v,e.y),by
      simp only [mem_product,mem_range];omega,rfl⟩))

theorem disjoint {P Q : Powers → Prop}
    (hP : ∀ e, P e → support a d e) (hQ : ∀ e, Q e → support a d e)
    (sep : ∀ e, P e → Q e → False) :
    Disjoint (spanOf (a:=a) (d:=d) P) (spanOf Q) := by
  classical
  have left : spanOf P ≤ LinearMap.ker (select a d P - LinearMap.id) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,he,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [LinearMap.sub_apply,LinearMap.id_apply,select_mono (hP _ he),if_pos he,sub_self]
  have right : spanOf Q ≤ LinearMap.ker (select a d P) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨e,he,rfl⟩
    apply LinearMap.mem_ker.mpr
    rw [select_mono (hQ _ he),if_neg (fun hp => sep _ hp he)]
  apply Submodule.disjoint_def.mpr
  intro v hv gv
  have l := LinearMap.mem_ker.mp (left hv)
  rw [LinearMap.sub_apply,LinearMap.id_apply,sub_eq_zero] at l
  exact l.symm.trans (LinearMap.mem_ker.mp (right gv))

#print axioms disjoint
end
end Harborth.TwoEven47.Grid
