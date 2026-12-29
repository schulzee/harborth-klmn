import Even47ColFactor
import Even47Reduction
import Even47ParityFinal
import Even47CopyRoutes

namespace Harborth.Even47.Limits
open Harborth.Even47.Cube Module LinearMap
noncomputable section
variable {a d n j : ℕ} {k I : Type} [Field k] [Fintype I]

/-- The source restriction acts before division. Three discarded layers
give degree at most n-4, hence quotient degree at most n-5. -/
def topLayers (k I : Type) [Field k] (n : ℕ) :
    (I × Fin n → k) →ₗ[k] (I × Fin 3 → k) where
  toFun v i := if h : n-3+i.2.val < n then v (i.1,⟨_,h⟩) else 0
  map_add' := by intros; ext1 i; split <;> rename_i h <;> simp [h]
  map_smul' := by intros; ext1 i; split <;> rename_i h <;> simp [h]

def trim (S : Submodule k (I × Fin n → k)) := S ⊓ ker (topLayers k I n)

theorem trim_degree {S : Submodule k (I × Fin n → k)} {v} (hv : v ∈ trim S)
    (i : I) (b : Fin n) (hb : n ≤ b.val+3) : v (i,b) = 0 := by
  let l : Fin 3 := ⟨b.val-(n-3),by omega⟩
  have e := congrFun (mem_ker.mp hv.2) (i,l)
  have hl : n-3+l.val = b.val := by unfold l; dsimp; omega
  simp only [topLayers,coe_mk,AddHom.coe_mk,hl,Fin.eta,dif_pos b.isLt,Pi.zero_apply] at e
  exact e

theorem trim_cost (S : Submodule k (I × Fin n → k)) :
    finrank k S ≤ finrank k (trim S) + Fintype.card I*3 := by
  let f := (topLayers k I n).comp S.subtype
  have h : (ker f).map S.subtype ≤ trim S := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x.property,hx⟩
  have t := Submodule.finrank_mono h
  rw [Submodule.finrank_map_subtype_eq] at t
  have u := Submodule.finrank_le (range f)
  rw [finrank_pi,Fintype.card_prod,Fintype.card_fin] at u
  rw [← f.finrank_range_add_finrank_ker,add_comm]
  exact add_le_add t u

def retained (D : B1 a d) (c : ℕ) :=
  let S := limitSpace D (c+4)
  finrank (K a d) (trim (S.map left)) +
    finrank (K a d) (trim ((S ⊓ ker left : Submodule (K a d)
      (Coeff (K a d) (U a d (c+4)) a d)).map right))

theorem retained_cost (D : B1 a d) (c : ℕ) :
    sigma D (c+4) ≤ 2*retained D c + 2*(4+5*P a d+2*4)*(max a d)^2 := by
  by_cases hj : c+4 ≤ min a d
  · have h := common_cost D hj
    have dim := common_dimension D (c+4)
    let S := limitSpace D (c+4)
    have l := trim_cost (S.map left)
    have r := trim_cost ((S ⊓ ker left : Submodule (K a d)
      (Coeff (K a d) (U a d (c+4)) a d)).map right)
    have cap : Fintype.card (U a d (c+4)) ≤ (max a d)^2 := by
      rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,sq]
      gcongr <;> omega
    dsimp only [sigma,retained] 
    dsimp only [S] at l r
    dsimp only at dim
    linarith only [h.1,h.2,dim,l,r,cap]
  · have h := sigma_le D (c+4)
    rcases le_total a d with t|t
    · rw [Nat.sub_eq_zero_of_le (show a ≤ c+4 by omega),zero_mul,mul_zero] at h
      omega
    · rw [Nat.sub_eq_zero_of_le (show d ≤ c+4 by omega),zero_mul,mul_zero,mul_zero] at h
      omega

#print axioms retained_cost
end
end Harborth.Even47.Limits
