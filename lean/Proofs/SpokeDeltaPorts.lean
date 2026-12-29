import SpokeDeltaVertical
import SpokeDeltaScale
namespace Harborth.BasePaper.Spoke.NoPole
open Harborth.BasePaper.Pencil Polynomial Finset
noncomputable section
variable {K : Type} [Field K] {a d l m n : ℕ}
set_option maxHeartbeats 1700000
open Harborth.ParallelSmallOdd Harborth.Paper1
variable (φ : K →+* Fr K) {z : Fr K} {U V : Tensor K a d}

variable {φ} (G : Grid K (2*a+1) (2*d))
  (hs : ∀ i, φ (G.s i) = cst K (G.s i))
  (ht : ∀ j, φ (G.t j) = (δ K * cst K ((G.t j)⁻¹))⁻¹)
  (nz : ∀ j, G.t j ≠ 0) [CharP K 2]

def terminalValue (U : Tensor K a d) (α : Fin a) (j : Fin (2*a+1) × Fin (2*d))
    (r : Grid.Term (2*a+1) (2*d)) :=
  (den G.w r)⁻¹ * G.w r ^ α.val * ev _ (G.w r) (G.s j.1) (sample U (G.w r) (G.t j.2))

def horValue (V : Tensor K a d) (α : Fin a) (j : Fin (2*a+1) × Fin (2*d))
    (i : Fin (2*a+1)) :=
  (den G.s i)⁻¹ * W G * G.s i ^ α.val *
    ev _ (G.s i) (G.s j.1) (top V ((G.t j.2)⁻¹)) / ((G.t j.2)⁻¹)^d

include hs ht nz in
lemma Prim.hor (b : Prim φ z U V) (α : Fin a) (j : Fin (2*a+1) × Fin (2*d))
    (i : Fin (2*a+1)) :
    Red (z / δ K ^ (2*d) * φ (terminalValue G U α j (.inl i))) (horValue G V α j i) := by
  have t := b.horizontal (G.s i) (G.t j.2) (G.s j.1) _ (inv_ne_zero (nz j.2)) (ht _) (hs _) (hs _)
  have h := ((((weight_h φ G hs ht nz i).mul ((Red.const (G.s i)).pow α.val)).mul t).div
    ((Red.const ((G.t j.2)⁻¹)).pow d) (pow_ne_zero _ (inv_ne_zero (nz j.2))))
  unfold horValue terminalValue
  rw [map_mul,map_mul,map_pow,show G.w (.inl i) = G.s i by rfl,hs i]
  convert h using 1
  have n0 := δ_ne (K:=K)
  have n1 := (map_ne_zero_iff _ (cst K).injective).mpr (inv_ne_zero (nz j.2))
  field_simp
  rw [one_div (G.t j.2),mul_div_cancel_right₀ _ (pow_ne_zero _ n1)]

include hs ht nz in
lemma Prim.vert (b : Prim φ z U V) (α : Fin a) (j : Fin (2*a+1) × Fin (2*d))
    (k : Fin (2*d)) :
    Red (z / δ K ^ (2*d) * φ (terminalValue G U α j (.inr k))) 0 := by
  have t := b.vertical (G.t k) (G.t j.2) (G.s j.1) _ (inv_ne_zero (nz j.2)) (ht _)
    (scale_t φ G ht k) (hs _) α
  have h := ((weight_v φ G hs ht nz k).mul t).div ((Red.const ((G.t j.2)⁻¹)).pow d)
    (pow_ne_zero _ (inv_ne_zero (nz j.2)))
  have pos := k.isLt
  rw [mul_zero,zero_div,show 2*a+1+(2*d-1) = 2*a+2*d by omega,pow_add] at h
  unfold terminalValue
  rw [map_mul,map_mul,map_pow,show G.w (.inr k) = G.t k by rfl]
  convert h using 1
  have n0 := δ_ne (K:=K)
  have n1 := (map_ne_zero_iff _ (cst K).injective).mpr (inv_ne_zero (nz j.2))
  field_simp
  rw [one_div (G.t j.2),mul_div_cancel_right₀ _ (pow_ne_zero _ n1)]

include hs ht nz in
lemma Prim.tree (b : Prim φ z U V) (α : Fin a) (j : Fin (2*a+1) × Fin (2*d))
    (i₀ : Fin (2*a+1)) (j₀ : Fin (2*d)) (i : Fin (2*a+1) × Fin (2*d)) :
    Red (z / δ K ^ (2*d) * φ (fill i₀ j₀ (terminalValue G U α j) i))
      (if i.2 = j₀ then horValue G V α j i.1 else 0) :=
  fill_red φ _ _ _ _ _ (b.hor G hs ht nz α j) (b.vert G hs ht nz α j) i

#print axioms Prim.tree
end
end Harborth.BasePaper.Spoke.NoPole
