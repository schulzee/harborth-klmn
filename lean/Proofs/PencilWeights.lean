import PencilNodes

namespace Harborth.BasePaper.Pencil
open Harborth.Upper
noncomputable section

variable {K : Type} [Field K] {l m n : ℕ} (L : Nodes K l m n)
def dA (i) := den L.s i * ∏ k, L.w k
def dB (j) := den L.t j
def dC (k) := L.w k ^ l * den L.w k

def edgeDen : Edge l m n → K
  | .inl (i,j) => dA L i * den (nodeA L i) (.inl j)
  | .inr (.inl (j,k)) => dB L j * den (nodeB L j) (.inr k)
  | .inr (.inr (k,i)) => dA L i * den (nodeA L i) (.inr k)

def μ (e) := (edgeDen L e)⁻¹

lemma AB (i j) : edgeDen L (.inl (i,j)) = dB L j * den (nodeB L j) (.inl i) := by
  simp only [edgeDen,dA,dB,nodeA,nodeB,denL]
  have eq : (∏ k, L.w k) * (∏ k, (L.t j + L.s i / L.w k)) =
      ∏ k, (L.s i + L.w k * L.t j) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k _
    rw [mul_add,mul_div_cancel₀ _ (L.nw k), add_comm]
  rw [← eq]; ring

lemma BC (j k) : edgeDen L (.inr (.inl (j,k))) =
    dC L k * den (nodeC L k) (.inr j) * L.t j ^ (n-1) := by
  simp only [edgeDen,dB,dC,nodeB,nodeC,denR]
  have x : (L.w k ^ l) * (∏ i, (L.t j + L.s i / L.w k)) =
      ∏ i, (L.w k * L.t j + L.s i) := by
    rw [show L.w k ^ l = (∏ _ : Fin l, L.w k) by simp, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [mul_add,mul_div_cancel₀ _ (L.nw k)]
  have y : den (fun a => L.w a * L.t j) k = den L.w k * L.t j ^ (n-1) := by
    simp [den,← add_mul,Finset.prod_mul_distrib]
  rw [← x,y]; ring

lemma CA (k i) : edgeDen L (.inr (.inr (k,i))) =
    dC L k * den (nodeC L k) (.inl i) * (L.s i / L.w k) ^ (n-1) := by
  simp only [edgeDen,dA,dC,nodeA,nodeC,denL,denR]
  have x : den (fun r => L.s r / L.w k) i * L.w k ^ l = den L.s i * L.w k := by
    have d : den (fun r => L.s r / L.w k) i = den L.s i / L.w k ^ (l-1) := by
      simp [den, ← add_div, Finset.prod_div_distrib]
    rw [d]
    conv => lhs; rhs; arg 2; rw [show l = l-1+1 by have := i.isLt; omega]
    rw [pow_succ, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ (L.nw k))]
  have y : den (fun a => L.s i / L.w a) k * (∏ a, L.w a) =
      den L.w k * (L.s i / L.w k) ^ (n-1) * L.w k := by
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ k), ← mul_assoc]
    congr 1
    have f (a) : (L.s i / L.w k + L.s i / L.w a) * L.w a =
        (L.w k + L.w a) * (L.s i / L.w k) := by
      rw [add_mul, div_mul_cancel₀ _ (L.nw a),add_mul,mul_div_cancel₀ _ (L.nw k)]
      ring
    unfold den
    rw [← Finset.prod_mul_distrib]
    simp [f,Finset.prod_mul_distrib,div_pow]
  calc
    _ = den L.s i * (∏ j, (L.s i / L.w k + L.t j)) *
          (den (fun a => L.s i / L.w a) k * (∏ a, L.w a)) := by ring
    _ = (den (fun r => L.s r / L.w k) i * L.w k ^ l) *
          (∏ j, (L.s i / L.w k + L.t j)) * den L.w k * (L.s i / L.w k) ^ (n-1) := by
      rw [x,y]; ring
    _ = _ := by ring

variable [CharP K 2]
lemma μ_ne (e) : μ L e ≠ 0 := by
  have a (i) : dA L i ≠ 0 := mul_ne_zero (den_ne L.hs i) (Finset.prod_ne_zero_iff.mpr fun k _ => L.nw k)
  apply inv_ne_zero
  rcases e with ⟨i,j⟩ | (⟨j,k⟩ | ⟨k,i⟩)
  · exact mul_ne_zero (a i) (den_ne (injA L i) _)
  · exact mul_ne_zero (den_ne L.ht j) (den_ne (injB L j) _)
  · exact mul_ne_zero (a i) (den_ne (injA L i) _)
#print axioms μ_ne
#print axioms CA
end
end Harborth.BasePaper.Pencil
