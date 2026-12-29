import ThreeOdd47PFactor

namespace Harborth.ThreeOdd47.PDiv
open Finset Module Polynomial Harborth.EvenStage.Positive.Filtration
open Harborth.Even47 (A BoxIndex BipTable F weight)
open Harborth.TwoEven47.TraceSystem
noncomputable section
variable {k n t : ℕ} {Z : Type} [Field Z] [Algebra F Z] [CharP Z 2]
variable (B : BipTable k (Fin n)) (l : A k → Z) (y : Fin n → Z) (b : Fin n) (hk : 2 ≤ k)

theorem injP (hl : Function.Injective l) : Function.Injective (quot B l y b t hk) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hz
  have z (r : A k) (e : Fin t) :
      (fun j : Fin k => (f.val (.inl (j,e))).eval (l r)) = 0 := by
    apply TwoEven47.recover hl (by simp [Even47.A]; omega)
    intro s
    simpa only [hz,Pi.zero_apply,zero_mul,sum_const_zero,mul_zero,mul_comm] using
      factor B l y b f hk hl e r s
  apply Subtype.ext
  obtain ⟨hw,hp⟩ := mem_space.mp f.property
  apply box_zero_of_le hl hw (by simp [Even47.A]; omega)
  intro r
  have p (j : Left k t) : ev (l r) f.val (.inl j) = 0 := congrFun (z r j.2) j.1
  funext i
  cases i with
  | inl j => exact p j
  | inr j =>
    simpa only [diff,p,mul_zero,sum_const_zero,zero_add,Pi.zero_apply] using
      ((mem_P B l y b r _).mp (hp r)).2 j

def moment (f : Source B l y b t) (i : Fin (n-t)) (g : BoxIndex k) :=
  ∑ r, weight l r * l r ^ g.2.val *
    First B l y b f.val r (⟨g.1.val,by omega⟩,i)

theorem moment_zero (hl : Function.Injective l) (f : Source B l y b t)
    (i : Fin (n-t)) (g : BoxIndex k) : moment B l y b hk f i g = 0 := by
  let j : Right k n t := (⟨g.1.val,by omega⟩,i)
  have eq (r : A k) : First B l y b f.val r j = (f.val (.inr j)).eval (l r) :=
    CharTwo.add_eq_zero.mp (((mem_P B l y b r _).mp ((mem_space.mp f.property).2 r)).2 j)
  change ∑ r, weight l r * l r ^ g.2.val * First B l y b f.val r j = 0
  simp_rw [eq]
  exact low_mu l (by omega) hl (mem_box.mp (mem_space.mp f.property).1 _) _ (by omega)

theorem expand_first (hl : Function.Injective l) (f : Source B l y b t)
    (r : A k) (i : Right k n t) :
    First B l y b f.val r i =
      ∑ c, ∑ s, ∑ e : Fin t, weight y c * y c ^ i.2.val * weight l s * l s ^ i.1.val *
        algebraMap F Z (B.R (r,b) (s,c)) * y c ^ e.val * ((l r + l s) *
          ∑ j : BoxIndex k, quot B l y b t hk f (e,j) * l r ^ j.1.val * l s ^ j.2.val) := by
  simp only [First,TwoEven47.TraceSystem.coeff,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_prod_type,sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [← factor B l y b f hk hl,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

#print axioms injP
#print axioms expand_first
end
end Harborth.ThreeOdd47.PDiv
