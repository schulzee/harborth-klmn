import OrderFreeRibbon
import OrderFreeCounter
namespace Harborth.OrderFree
open Finset Module
noncomputable section
variable {K : Type} [Field K] {N M : ℕ} (A : Axis N) (P : Axis M)
def cycle (x : Grid N M → K) : Prop :=
  (∀ i, ∑ p, x (i,p) = 0) ∧ (∀ p, ∑ i, x (i,p) = 0)

theorem annihilate {x : Grid N M → K} (hx : cycle x) (u : Fin N → K) (s : Fin M → K) :
    ∑ e, x e * (u e.1 + s e.2) = 0 := by
  simp only [Grid,Fintype.sum_prod_type,mul_add,sum_add_distrib]
  rw [Finset.sum_comm (f:=fun i p => x (i,p) * s p)]
  simp only [← sum_mul,hx.1,hx.2,zero_mul,sum_const_zero,zero_add]

theorem axis_cycle {x y : Grid N M → K} (hx : cycle x) (hy : cycle y) :
    ∑ e, ∑ f, x e * y f * ribbon A P K e f = 0 := by
  let L (i : Fin N) (f : Grid N M) :=
    A.bit K i f.1 * P.sideBit K f.2 + A.sideBit K i + A.sideBit K i * P.sideBit K f.2 +
    A.bit K i f.1 + (if i = f.1 then 1 + A.sideBit K i else 0)
  let R (p : Fin M) (f : Grid N M) :=
    A.sideBit K f.1 * P.bit K p f.2 + P.sideBit K p + A.sideBit K f.1 * P.sideBit K p +
    P.bit K p f.2 + (if p = f.2 then P.sideBit K p else 0)
  have z (e f : Grid N M) : x e * y f * ribbon A P K e f =
      y f * (x e * (L e.1 f + R e.2 f)) +
      x e * (y f * (A.bit K f.1 e.1 * P.sideBit K e.2 + A.sideBit K e.1 * P.bit K f.2 e.2)) := by
    simp only [L,R,ribbon,mask,rev,residue,incident,tensor,Pi.add_apply]
    ring
  simp_rw [z,sum_add_distrib]
  rw [Finset.sum_comm (f:=fun e f => y f * (x e * (L e.1 f + R e.2 f)))]
  have u (f : Grid N M) := annihilate hx (fun i => L i f) (fun p => R p f)
  have v (e : Grid N M) := annihilate hy (fun j => A.bit K j e.1 * P.sideBit K e.2)
    (fun q => A.sideBit K e.1 * P.bit K q e.2)
  simp only [← mul_sum,u,v,mul_zero,sum_const_zero,zero_add]

variable [CharP K 2]
theorem path_key (ca : corner A) (cp : corner P) (u : Fin N → K) (s : Fin M → K)
    (J : Arr K N M) (x y z t) :
    pair (weight u s J x y z t) (basePaths A P (ribbon A P K)) =
      key A P u s J x y z t := by
  refine sum_congr rfl fun e _ => sum_congr rfl fun f _ => ?_
  by_cases hi : e.1 = f.1
  · simp [weight,hi,CharTwo.add_self_eq_zero]
  by_cases hp : e.2 = f.2
  · simp [weight,hp,CharTwo.add_self_eq_zero]
  exact congrArg (weight u s J x y z t e f * ·) (paths A P ca cp _ _ _ _ hi hp)

#print axioms axis_cycle
#print axioms path_key
end
end Harborth.OrderFree
