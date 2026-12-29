import TwoEven47InjectSystem
namespace Harborth.TwoEven47.Inject
open Harborth.Even47
open Harborth.Even47.Ordered (mon_mem spanOf)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ} {G : B1 a b} {D : Poly a b} {U V : Tail a b}
set_option maxHeartbeats 250000

def weakA (G : B1 a b) :=
  Grid.ASpace a b ⊓ Grid.perp (Grid.form G) (Grid.coreSpace a b ⊔ Grid.ASpace a b)

def edgeSpace (G : B1 a b) :=
  span a b (fun _ _ s t => s<a ∧ t+1<b) ⊔ Submodule.comap tab.toLinearMap (weakA G)

private theorem weak_zero {P : Poly a b} (hp : tab P ∈ weakA G)
    {x y s t : ℕ} (hx : x<a) (hy : y<b) (hs : s+1<a) (ht : t<b) :
    M G (wz * P * mono x y s t) = 0 := by
  have hL : Ordered.rev (tab (mono x y s t : Poly a b)) ∈ Grid.coreSpace a b ⊔ Grid.ASpace a b := by
    rw [← tab_rev,rev_mono,tab_mono]
    by_cases h : y+1=b
    · apply Submodule.mem_sup_right
      apply mon_mem
      simp only [Grid.fringeA]; omega
    · apply Submodule.mem_sup_left
      apply mon_mem
      simp only [Grid.core]; omega
  have f := hp.2 _ hL
  rw [← Positive.via] at f
  change Positive.M G (tab _) = _
  rw [map_mul tab,map_mul tab,tab_wz]
  exact f

theorem edge_wz (h : D ∈ edgeSpace G) {x y s t : ℕ}
    (hx : x<a) (hy : y<b) (hs : s+1<a) (ht : t<b) :
    M G (wz * D * mono x y s t) = 0 := by
  obtain ⟨P,hP,Q,hQ,rfl⟩ := Submodule.mem_sup.mp h
  rw [mul_add,add_mul,map_add,weak_zero (P:=Q) (G:=G) hQ hx hy hs ht,add_zero]
  have hw : (wz : Poly a b) ∈ span a b (fun _ _ s t => s≤1 ∧ t≤1) := by
    rw [show (wz : Poly a b) = mono 1 1 0 0 + mono 1 0 0 1 + mono 0 1 1 0 + mono 0 0 1 1 by
      simp [wz,mono]; ring]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;> exact mono_mem (by decide)
  apply free_target
  have hwp : wz * P ∈ span a b (fun _ _ s t => s≤a ∧ t<b) :=
    span_mul hw hP (by intros;omega)
  rw [mul_comm (wz * P) (mono x y s t)]
  exact span_mul (mono_mem (x:=x) (y:=y) (s:=s) (t:=t) (P := fun _ _ u v => u+1<a ∧ v<b) ⟨hs,ht⟩) hwp (by intros;omega)

theorem edge_zero (h : D + U.r 0 ∈ edgeSpace G) (reg : Regular G U)
    {x y s t : ℕ} (hx : x<a) (hy : y<b) (hs : s+1<a) (ht : t<b) :
    M G (wz * D * mono x y s t) = 0 := by
  have r := edge_wz h hx hy hs ht
  have z := reg.van 0 (mono x y s t) (mono_mem (by unfold tbox;omega))
  rw [mul_add,add_mul,map_add,z,add_zero] at r
  exact r

#print axioms edge_zero
end
end Harborth.TwoEven47.Inject
