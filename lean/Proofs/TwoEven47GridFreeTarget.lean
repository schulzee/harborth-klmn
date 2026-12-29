import TwoEven47GridExtract
import TwoEven47GridBHigh
namespace Harborth.TwoEven47.Positive
open Even47 Finset Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift Harborth.TwoEven47.Special
open Harborth.ThreeOdd47.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

open Path
theorem free (D : B1 a d) {e : Powers} (he : short a d e.y e.v) :
    M D (mono e) = 0 := by
  let N : Kernel (K a d) a d := fun p q r t => bit D p q (.inl r) + bit D p q (.inr t)
  have e' : M D (mono e) = pair N (mon s u e.s e.u) (mon s u e.y e.v) := by
    rw [← mono_sum]
    simp only [M,LinearMap.coe_mk,AddHom.coe_mk,w,N,mul_assoc]
  rw [e']
  unfold pair applyGrid
  apply sum_eq_zero; intro p _
  apply sum_eq_zero; intro q _
  apply mul_eq_zero_of_right
  exact separated (mon_cycle s_injective u_injective he.1 he.2)
    (fun r => bit D p q (.inl r)) (fun t => bit D p q (.inr t))

theorem product_free (D : B1 a d) {J L : Slot a d} {P Q : Powers → Prop}
    (hj : J ∈ spanOf P) (hl : L ∈ spanOf Q)
    (hyp : ∀ e, P e → ∀ f, Q f → short a d (e.y+f.y) (e.v+f.v)) : M D (J * L) = 0 := by
  have hr : rev L ∈ spanOf (fun f => Q f.flip) := rev_span hl
  suffices h : M D (1 * J * rev (rev L)) = 0 by rw [one_mul] at h;exact h
  refine Grid.test 1 (M D) ?_ hj hr
  intro e he f hf
  rw [one_mul,rev_mono]
  have eq : (mono e * mono f.flip : Slot a d) =
      mono ⟨e.u+f.flip.u,e.s+f.flip.s,e.v+f.flip.v,e.y+f.flip.y⟩ := by
    funext q p t r; simp only [Pi.mul_apply,mono,pow_add];ring
  rw [eq]
  exact free D (hyp e he f.flip hf)

theorem via (D : B1 a d) (J L : Slot a d) :
    M D (wz a d * J * rev L) = Grid.form D J L := by
  rw [Grid.via_form]
  change M D _ = viaSum D (wz a d * rev J * L)
  simp only [M,LinearMap.coe_mk,AddHom.coe_mk,viaSum,rev,wz,Pi.mul_apply,w,bit,Path.via]
  conv_rhs =>
    arg 2; ext
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl;intro p _
  conv_rhs =>
    arg 2;ext
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl;intro q _
  apply sum_congr rfl;intro r _
  apply sum_congr rfl;intro t _
  by_cases x : p = r
  · subst r; simp [CharTwo.add_self_eq_zero]
  by_cases y : q = t
  · subst t; simp [CharTwo.add_self_eq_zero]
  rw [D.separate (.inr (.inl r)) (.inl (p,q)) (by simp [ends,x]),
      D.separate (.inr (.inr t)) (.inl (p,q)) (by simp [ends,y])]
  ring

#print axioms product_free
#print axioms via
end
end Harborth.TwoEven47.Positive
