import PencilSpectralAlgebra
namespace Harborth.BasePaper.Pencil.Spectrum
open Harborth.Upper
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a b c : ℕ}
  (L : Labels K a b c) (D : Drawing a b c) (z : Z K a b c) (v : Vertex a b c)

omit [CharP K 2] in
theorem split_sum (B : E a b c → E a b c → K)
    (hb : ∀ e d, B e d ≠ 0 → incident v e ∧ incident v d) :
    (∑ e, ∑ d, B e d) = (∑ e, B e e) +
      (∑ e, ∑ d, if ordered D v e d then B e d + B d e else 0) := by
  let A e d := if ordered D v e d then B e d else 0
  let T e d := if ordered D v e d then B d e else 0
  have eq (e d) : B e d = (if e = d then B e e else 0) + (A e d + T d e) := by
    by_cases he : e = d
    · subst e; simp [A,T,ordered]
    by_cases hn : B e d = 0
    · simp [A,T,he,hn]
    obtain ⟨h1,h2⟩ := hb e d hn
    obtain ⟨ie,ce⟩ := other_incident h1
    obtain ⟨id,cd⟩ := other_incident h2
    have neq : other v e ≠ other v d := by
      intro t
      rw [← t] at id
      exact he (unique_edge h1 h2 ie id (fun h => ce (congrArg color h)))
    rcases lt_or_gt_of_ne (D.distinct _ _ _ ce cd neq) with t|t <;>
      simp [A,T,ordered,h1,h2,he,t,t.not_gt]
  conv => lhs; arg 2; ext e; arg 2; ext d; rw [eq]
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  rw [Finset.sum_comm (f:=fun e d => T d e)]
  simp [A,T,ite_add_zero,Finset.sum_add_distrib]

def term (e d : E a b c) := μ L e * (Q L z e d + Q L z d e)
def prefixAt (d : E a b c) (i : Id a b c) :=
  ∑ e, if ordered D v e d then term L z e d * X L e i else 0

theorem glue (hz : LocalTests L D z) (i j : Id a b c) :
    (∑ d, W L v d * (α L z d * X L d i + prefixAt L D z v d i) * X L d j) = 0 := by
  let B e d := W L v e * W L v d * (X L e i * X L d j) * Q L z e d
  have hb (e d) (h : B e d ≠ 0) : incident v e ∧ incident v d := by
    by_contra! no
    by_cases he : incident v e
    · exact h (by simp [B,W,no he])
    exact h (by simp [B,W,he])
  have ht : (∑ e, ∑ d, B e d) = 0 := total L z v i j
  rw [split_sum D v B hb] at ht
  have hd (d) : W L v d * (α L z d * X L d i) * X L d j = B d d := by
    unfold B W α; split <;> ring
  simp only [mul_add,add_mul,hd,Finset.sum_add_distrib]
  refine Eq.trans ?_ ((congrArg₂ (· + ·) ht (alternates L D z v hz i j)).trans (zero_add _))
  rw [add_assoc]
  congr 1
  simp only [prefixAt,Finset.mul_sum,Finset.sum_mul,mul_ite,ite_mul,mul_zero,zero_mul]
  rw [Finset.sum_comm,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  split
  · rename_i h
    simp only [B,W,if_pos h.1,if_pos h.2.1,term]
    ring_nf
    simp [show (2 : K) = 0 by simpa using CharP.cast_eq_zero K 2]
  · simp

#print axioms glue
end
end Harborth.BasePaper.Pencil.Spectrum
