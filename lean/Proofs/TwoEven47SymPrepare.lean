import TwoEven47BridgeInput
import TwoEven47SymCap
import TwoEven47MaskCentral
import TwoEven47HalfOrth
import TwoEven47HalfCalc
import TwoEven47StartEdge

/-! R95 v2 §10.4. Prepare both orientations of a symmetric input. -/
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 (B1)
open Harborth.TwoEven47.Exchange (scalar)
noncomputable section
variable {a b : ℕ} {G : B1 a b} {U V : Tail a b} {D X Y : Poly a b}

private theorem same_positive (h : Input G D U V X Y) (sym : rev D = D) :
    (∀ i, 0 < i → U.r i = V.r i) ∧ center U D ∈ central a b ∧ center V D ∈ central a b :=
  sym_cap h.left.reg h.right.reg h.cen sym h.left.edge h.right.edge

private theorem same_center (h : Input G D U V X Y) (sym : rev D = D) :
    U.r 0 + Y ∈ central a b := by
  have z : U.r 0 + V.r 0 ∈ central a b := by
    rw [U.recurs 0,V.recurs 0,(same_positive h sym).1 1 (by decide),
      add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]
    exact Submodule.add_mem _
      (span_mono (by unfold dim; intros; omega) (h.left.reg.size 0))
      (span_mono (by unfold dim; intros; omega) (h.right.reg.size 0))
  have q := Submodule.add_mem (central a b) z
    (span_mono (by unfold gapB; intros; omega) h.right.diff)
  rwa [← add_assoc,add_assoc (U.r 0),CharTwo.add_self_eq_zero,add_zero] at q

private theorem sym_bounds (h : Input G D U V X Y) (sym : rev D = D) :
    D ∈ four a b (2*a-1) (2*b-1) (a+b-2) (a+b-2) := by
  have k : D ∈ span a b (capB a b) := by
    rw [← sym]
    exact span_rev h.bounds (by unfold capA capB; intros; omega)
  exact span_mono (by unfold capA capB; intros; omega) (span_both h.bounds k)

set_option maxHeartbeats 700000 in
private theorem sym_ready (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : Input G D U V X Y) (sym : rev D = D)
    (ht : ∀ x y s t : ℕ, x<a → y<b → s<a → t+1<b → M G (wz * D * mono x y s t)=0) :
    Ready G U D := by
  have hd := sym_bounds h sym
  have hc := (same_positive h sym).2.1
  have rest := central_nonmax ha hb h.gone sym hd
    (fun _ _ _ _ => edge_zero h.edge h.left.reg) ht
  obtain ⟨N,sum,nx,caps,orth⟩ := half_orth sym h.alt hd hc
    (span_mono (by unfold capA; intros; omega) h.left.bound)
    (span_mono (by unfold capB; intros; omega) h.right.caps)
    (same_center h sym) h.test rest
  have calculation := half_calc ha hb h.alt h.gone
    (span_mono (by unfold capA; intros; omega) h.bounds) sum nx caps orth
  refine ⟨⟨h.left.reg,hc,sym,h.gone⟩,h.alt,?_⟩
  intro e he g hg t ht y hy
  exact (calculation e he.le g hg t ht y hy).trans (edge_left h.edge e he g hg t ht y hy)

theorem symmetric_prepared (ha : 2 ≤ a) (hb : 2 ≤ b) {X Y : Poly a b}
    (h : Both G D U V X Y) (sym : rev D = D) : Prepared G D := by
  obtain ⟨u,v⟩ := h
  rw [sym] at v
  have s : rev (swap D) = swap D := by rw [← swap_rev,sym]
  refine ⟨U,V,sym_ready ha hb u sym ?_,sym_ready hb ha v s ?_,(same_positive u sym).1⟩
  · intro x y r t hx hy hr ht
    apply scalar.injective
    rw [← M_swap,map_zero,map_mul swap,map_mul swap,swap_wz,swap_mono]
    exact edge_zero v.edge v.left.reg hy hx ht hr
  · intro x y r t hx hy hr ht
    have k := congrArg scalar (edge_zero u.edge u.left.reg hy hx ht hr)
    rwa [← M_swap,map_zero,map_mul swap,map_mul swap,swap_wz,swap_mono] at k

#print axioms symmetric_prepared

end
end Harborth.TwoEven47.Inject
