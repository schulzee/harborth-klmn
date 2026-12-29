import Even47Represent
import Even47Main

namespace Harborth.Even47
open Finset Ordered

theorem orthogonal_all {a d : ℕ} (aa : 2 ≤ a) (dd : 2 ≤ d) (D : B1 a d)
    (f g : Domain D) : onBoth D (fun z => value D z f * value D z.swap g) = 0 := by
  have ha : 0 < a := by omega
  have h := Ordered.isotropic aa dd (poly_mem ha f) (reverse_W (poly_mem ha g))
  refine Eq.trans ?_ h
  change _ = slotSum D _
  simp only [onBoth,Fintype.sum_prod_type,slotSum]
  apply sum_congr rfl; intro p _
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro r _
  apply sum_congr rfl; intro q _
  simp only [Pi.mul_apply,wz,rev,Prod.swap_prod_mk,scale,Path.entry]
  by_cases hp : p = r
  · simp [hp,CharTwo.add_self_eq_zero]
  by_cases hi : i = q
  · simp [hi,CharTwo.add_self_eq_zero]
  rw [value_poly ha f hp hi,value_poly ha g (Ne.symm hp) (Ne.symm hi)]
  ring

theorem orthogonality : Orthogonality :=
  fun ha hd D _ => orthogonal_all ha hd D

theorem grid_of_injective (inj : Injectivity) : OneGrid :=
  grid_of_evaluation inj orthogonality

theorem paper_of_three (inj : Injectivity) (g : Parity.GridBridge) (r : Copy.PolygonalRouting) :
    OneGrid ∧ Parity.T1 ∧ Parity.T2 :=
  conclusions inj orthogonality g r

#print axioms orthogonal_all
#print axioms orthogonality
#print axioms grid_of_injective
#print axioms paper_of_three
end Harborth.Even47
