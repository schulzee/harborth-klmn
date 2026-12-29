import SpokeDeltaReduce
import ParallelSmallOddLift
namespace Harborth.BasePaper.Spoke.NoPole
open Harborth.BasePaper.Pencil Polynomial Finset
noncomputable section
variable {K : Type} [Field K] {a d l m n : ℕ}
set_option maxHeartbeats 1700000

open Harborth.ParallelSmallOdd
variable (φ : K →+* Fr K) (G : Grid K l m)
  (hs : ∀ i, φ (G.s i) = cst K (G.s i))
  (ht : ∀ j, φ (G.t j) = (δ K * cst K ((G.t j)⁻¹))⁻¹)

def W (G : Grid K l m) := ∏ i, (G.t i)⁻¹

include ht in
lemma scale_t (j : Fin m) : δ K * φ (G.t j) = cst K (G.t j) := by
  rw [ht,mul_inv,← mul_assoc,mul_inv_cancel₀ δ_ne,one_mul,map_inv₀,inv_inv]

include ht in
lemma scale_den_t (j : Fin m) :
    δ K ^ (m-1) * φ (den G.t j) = cst K (den G.t j) := by
  rw [den,map_prod,map_prod]
  have e : δ K ^ (m-1) = ∏ _i ∈ univ.erase j, δ K := by simp
  rw [e,← prod_mul_distrib]
  exact prod_congr rfl fun k _ => by rw [map_add,mul_add,scale_t φ G ht,scale_t φ G ht,map_add]

include hs in
lemma scale_den_s (i : Fin l) : φ (den G.s i) = cst K (den G.s i) := by
  simp only [den,map_prod,map_add,hs]

include hs ht in
lemma scale_pair (i : Fin l) (j : Fin m) :
    Red (δ K * φ (G.t j + G.s i)) (G.t j) := by
  rw [map_add,mul_add,scale_t φ G ht,hs]
  simpa only [zero_mul,add_zero] using
    (Red.const (G.t j)).add (Red.var.mul (Red.const (G.s i)))

variable (nz : ∀ j, G.t j ≠ 0) [CharP K 2]
include hs ht nz in
lemma weight_h (i : Fin l) :
    Red (φ ((den G.w (.inl i))⁻¹) / δ K ^ m) ((den G.s i)⁻¹ * W G) := by
  have r : Red (δ K ^ m * φ (den G.w (.inl i))) (den G.s i * ∏ j, G.t j) := by
    unfold Grid.w
    rw [denL,map_mul,scale_den_s φ G hs,map_prod]
    rw [show δ K ^ m = ∏ _j : Fin m, δ K by simp,mul_left_comm,← prod_mul_distrib]
    exact (Red.const _).mul (Red.prod (fun j _ => by rw [add_comm]; exact scale_pair φ G hs ht i j))
  have t := r.inv (mul_ne_zero (den_ne G.hs i) (prod_ne_zero_iff.mpr (fun j _ => nz j)))
  simpa only [map_inv₀,div_eq_mul_inv,mul_inv_rev,W,prod_inv_distrib,mul_comm] using t

include hs ht nz in
lemma weight_v (j : Fin m) :
    Red (φ ((den G.w (.inr j))⁻¹) / δ K ^ (l+(m-1)))
      ((G.t j ^ l * den G.t j)⁻¹) := by
  have t : Red (δ K ^ l * φ (∏ i, (G.t j + G.s i))) (G.t j ^ l) := by
    rw [map_prod,show δ K ^ l = ∏ _i : Fin l, δ K by simp,← prod_mul_distrib,
      show G.t j ^ l = ∏ _i : Fin l, G.t j by simp]
    exact Red.prod (fun i _ => scale_pair φ G hs ht i j)
  have r := (t.mul (Red.const (den G.t j))).inv
    (mul_ne_zero (pow_ne_zero _ (nz j)) (den_ne G.ht j))
  unfold Grid.w
  rw [denR,map_inv₀,map_mul,pow_add]
  rw [← scale_den_t φ G ht] at r
  convert r using 1
  rw [div_eq_mul_inv,← mul_inv_rev]
  ring_nf

include hs ht nz in
lemma weight_base (i : Fin l) (j : Fin m) :
    Red (φ (G.base i j) / δ K ^ m) ((den G.s i)⁻¹ * (den G.t j)⁻¹ * (G.t j)⁻¹) := by
  have r := (Red.const ((den G.s i)⁻¹ * (den G.t j)⁻¹)).mul
    ((scale_pair φ G hs ht i j).inv (nz j))
  rw [map_mul,map_inv₀,map_inv₀,← scale_den_t φ G ht] at r
  rw [Grid.base,map_mul,map_mul,map_inv₀,map_inv₀,map_inv₀,scale_den_s φ G hs]
  convert r using 1
  rw [show δ K ^ m = δ K ^ (m-1) * δ K by
    rw [← pow_succ,Nat.sub_add_cancel (by have := j.isLt; omega : 1 ≤ m)]]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end
end Harborth.BasePaper.Spoke.NoPole
