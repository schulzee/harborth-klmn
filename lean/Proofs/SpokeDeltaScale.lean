import SpokeDeltaWeights
import SpokeBalanceFill
namespace Harborth.BasePaper.Spoke.NoPole
open Harborth.BasePaper.Pencil Polynomial Finset
noncomputable section
variable {K : Type} [Field K] {a d l m n : ℕ}
set_option maxHeartbeats 1700000

open Harborth.ParallelSmallOdd Harborth.Paper1 Harborth.Ribbon
open scoped Classical

lemma matrix_const (φ : K →+* Fr K) (D : TripArc.Stars l m n) (e f) :
    φ (D.matrix K e f) = cst K (D.matrix K e f) := by
  have z (p : Prop) [Decidable p] : φ (if p then 1 else 0) = cst K (if p then 1 else 0) := by
    split <;> simp
  simp only [TripArc.Stars.matrix,interaction,Segment.score,Segment.above,Segment.below,
    map_list_sum,List.map_map,Function.comp_def,map_add,z]

lemma W_ne (G : Grid K l m) (nz : ∀ j, G.t j ≠ 0) : W G ≠ 0 :=
  prod_ne_zero_iff.mpr (fun i _ => inv_ne_zero (nz i))

lemma invert_weight [CharP K 2] (G : Grid K l (2*d)) (nz : ∀ j, G.t j ≠ 0)
    (hd : 0 < d) (j : Fin (2*d)) :
    (den G.t j)⁻¹ * (G.t j)⁻¹ / ((G.t j)⁻¹)^d =
    W G * lagrangeWeight (fun i => (G.t i)⁻¹) j * ((G.t j)⁻¹)^(d-1) := by
  let u := fun i => (G.t i)⁻¹
  have hu (i) : u i ≠ 0 := inv_ne_zero (nz i)
  have e (i) : G.t j + G.t i = (u j + u i) / (u j * u i) := by
    dsimp [u]; field_simp [nz]; ring
  have eq : den G.t j = den u j / ((u j)^(2*d-2) * W G) := by
    unfold den
    simp_rw [e]
    rw [prod_div_distrib,prod_mul_distrib,prod_const,
      show (univ.erase j).card = 2*d-1 by simp,
      show W G = u j * ∏ i ∈ univ.erase j, u i by exact (mul_prod_erase _ _ (mem_univ j)).symm,
      ← mul_assoc,← pow_succ,show 2*d-2+1 = 2*d-1 by omega]
  have t : lagrangeWeight u j = (den u j)⁻¹ := by
    simp [lagrangeWeight,den,CharTwo.sub_eq_add]
  change (den G.t j)⁻¹ * u j / u j ^ d = W G * lagrangeWeight u j * u j ^ (d-1)
  rw [eq,t,inv_div,div_eq_mul_inv,div_eq_mul_inv,
    show 2*d-2 = d-1+(d-1) by omega,pow_add]
  have e' : u j ^ d = u j ^ (d-1) * u j := by rw [← pow_succ,Nat.sub_add_cancel hd]
  rw [e']
  field_simp [hu]

lemma fill_red (φ : K →+* Fr K) (z : Fr K) (i₀ : Fin l) (j₀ : Fin m)
    (v : Grid.Term l m → K) (h : Fin l → K)
    (hor : ∀ i, Red (z * φ (v (.inl i))) (h i))
    (vert : ∀ j, Red (z * φ (v (.inr j))) 0)
    (i : Fin l × Fin m) :
    Red (z * φ (fill i₀ j₀ v i)) (if i.2 = j₀ then h i.1 else 0) := by
  have t : Red (z * φ (∑ j, v (.inr j))) 0 := by
    rw [map_sum,mul_sum]
    simpa using Red.sum (S:=univ) vert
  simp only [fill,LinearMap.coe_mk,AddHom.coe_mk,map_add,mul_add]
  split_ifs <;> simp only [map_zero,mul_zero,map_add,mul_add,add_zero,zero_add]
  all_goals first | exact hor _ | exact Red.zero | exact vert _ | simpa using (hor i.1).add ((vert i.2).add t)

#print axioms invert_weight
#print axioms fill_red
end
end Harborth.BasePaper.Spoke.NoPole
