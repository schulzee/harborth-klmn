import OrderBasis

namespace Harborth.OrderFree
open Harborth.Paper1 Finset
noncomputable section
variable {K : Type} [Field K] {N M : ℕ}
variable (A : Axis N) (P : Axis M) (u : Fin N → K) (s : Fin M → K)

def weight (J : Arr K N M) (x : Fin N → K) (y : Fin M → K)
    (c : Fin N → K) (l : Fin M → K) : Arr K N M :=
  fun e f => J e f * (u e.1 + u f.1) * (s e.2 + s f.2) *
    (lagrangeWeight u e.1 * x e.1) * (lagrangeWeight u f.1 * c f.1) *
    (lagrangeWeight s e.2 * y e.2) * (lagrangeWeight s f.2 * l f.2)

def key (J : Arr K N M) (x : Fin N → K) (y : Fin M → K)
    (c : Fin N → K) (l : Fin M → K) : K :=
  pair (weight u s J x y c l) (pathMask A P K)

set_option maxHeartbeats 1200000 in
theorem key_four (J : Arr K N M) : FourLinear (key A P u s J) := by
  constructor <;> intros <;>
    simp only [key,pair,weight,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,
      ← sum_add_distrib]
  all_goals
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring

theorem key_add (J J' : Arr K N M) (x : Fin N → K) (y : Fin M → K)
    (c : Fin N → K) (l : Fin M → K) :
    key A P u s (J+J') x y c l = key A P u s J x y c l + key A P u s J' x y c l := by
  simp only [key,pair,weight,Pi.add_apply,add_mul,sum_add_distrib]

theorem key_smul (a : K) (J : Arr K N M) (x : Fin N → K) (y : Fin M → K)
    (c : Fin N → K) (l : Fin M → K) :
    key A P u s (a • J) x y c l = a * key A P u s J x y c l := by
  simp only [key,pair,weight,Pi.smul_apply,smul_eq_mul,mul_sum,mul_assoc]

#print axioms key_four
#print axioms key_add
#print axioms key_smul
end
end Harborth.OrderFree
