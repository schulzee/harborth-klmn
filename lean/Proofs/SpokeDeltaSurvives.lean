import SpokeDeltaPorts
import SpokeNoPoleColumn
namespace Harborth.BasePaper.Spoke.NoPole
open Harborth.BasePaper.Pencil Polynomial Finset
noncomputable section
variable {K : Type} [Field K] {a d l m n : ℕ}
set_option maxHeartbeats 1700000
open Harborth.ParallelSmallOdd Harborth.Paper1
variable (φ : K →+* Fr K) {z : Fr K} {U V : Tensor K a d}

variable {φ} (G : Grid K (2*a+1) (2*d)) (P : TripArc.Stars (2*a+1) (2*d) n)
  (hs : ∀ i, φ (G.s i) = cst K (G.s i))
  (ht : ∀ j, φ (G.t j) = (δ K * cst K ((G.t j)⁻¹))⁻¹)
  (nz : ∀ j, G.t j ≠ 0) [CharP K 2]

abbrev EdgePair (a d : ℕ) := Fin (2*a+1) × Fin (2*d)
def term (V : Tensor K a d) (k : Fin (2*d)) (α γ : Fin a) (j : EdgePair a d) (i : Fin (2*a+1)) :=
  (lagrangeWeight (fun r => (G.t r)⁻¹) j.2 * ((G.t j.2)⁻¹) ^ (d-1)) *
    ((den G.s i)⁻¹ * (den G.s j.1)⁻¹ * ev _ (G.s i) (G.s j.1) (top V ((G.t j.2)⁻¹)) *
      G.s i ^ α.val * G.s j.1 ^ γ.val * P.matrix K (.inl (i,k)) (.inl j))


include hs ht nz in
lemma Prim.oneTerm (hd : 0 < d) (b : Prim φ z U V)
    (i₀ : Fin (2*a+1)) (k : Fin (2*d)) (α γ : Fin a) (j i : EdgePair a d) :
    Red (z / δ K ^ (2*d) / δ K ^ (2*d) *
      φ (fill i₀ k (terminalValue G U α j) i * G.base j.1 j.2 * G.s j.1 ^ γ.val *
        P.matrix K (.inl i) (.inl j)))
      (if i.2 = k then W G ^ 2 * term G P V k α γ j i.1 else 0) := by
  have h := (((b.tree G hs ht nz α j i₀ k i).mul (weight_base φ G hs ht nz j.1 j.2)).mul
    ((Red.const (G.s j.1)).pow γ.val)).mul (Red.const (P.matrix K (.inl i) (.inl j)))
  rw [map_mul,map_mul,map_mul,map_pow,hs,matrix_const]
  convert h using 1
  · ring
  · split
    · rename_i eq
      unfold term horValue
      have e := invert_weight G nz hd j.2
      have m : P.matrix K (.inl (i.1,k)) (.inl j) = P.matrix K (.inl i) (.inl j) := by
        rw [← eq]
      rw [m,pow_two]
      linear_combination -(W G * (den G.s i.1)⁻¹ * (den G.s j.1)⁻¹ *
        ev _ (G.s i.1) (G.s j.1) (top V ((G.t j.2)⁻¹)) * G.s i.1 ^ α.val *
        G.s j.1 ^ γ.val * P.matrix K (.inl i) (.inl j)) * e
    · ring

def Boundary (U : Tensor K a d) : Prop :=
  ∀ (i₀ : Fin (2*a+1)) (k : Fin (2*d)) (α γ : Fin a),
    ∑ j : EdgePair a d, ∑ i : EdgePair a d,
      fill i₀ k (terminalValue G U α j) i * G.base j.1 j.2 * G.s j.1 ^ γ.val *
        P.matrix K (.inl i) (.inl j) = 0

include hs ht nz in
theorem Prim.survive (hd : 0 < d) (b : Prim φ z U V) (bd : Boundary G P U) (k : Fin (2*d)) :
    Survives G.s P (fun j => (G.t j)⁻¹) V k := by
  intro α γ
  have h := Red.sum (S:=univ) (fun j => Red.sum (S:=univ) (b.oneTerm G P hs ht nz hd 0 k α γ j))
  have e := h.at_zero (by
    simp only [← mul_sum,← map_sum]
    rw [bd 0 k α γ,map_zero,mul_zero])
  simp only [Fintype.sum_prod_type,sum_ite_eq',mem_univ,if_true] at e
  simp only [← mul_sum] at e
  have out := (mul_eq_zero.mp e).resolve_left (pow_ne_zero _ (W_ne G nz))
  rw [sum_comm] at out
  refine Eq.trans ?_ out
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm (f:=fun i r => term G P V k α γ (i,j) r)]
  simp only [term,mul_sum]
  
#print axioms Prim.survive
end
end Harborth.BasePaper.Spoke.NoPole
