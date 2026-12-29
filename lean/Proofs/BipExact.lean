import BipApprox
import BipSupport
import BipConvert
import BipAlgebra
import BipUpper
import HarborthArc

namespace Harborth.Bip
open Harborth.Two Harborth.Two.GridModel Harborth.Ribbon Harborth.MainConjecture
open scoped Classical
variable {m n : ℕ}

private theorem balanced_cycle (z : Cell m n → F)
    (a : ∀ i, ∑ j, z (i,j) = 0) (b : ∀ j, ∑ i, z (i,j) = 0) :
    cycle (V := Row m ⊕ Row n) (fun e => .inl e.1) (fun e => .inr e.2) z := by
  intro v
  cases v <;> simp [Fintype.sum_prod_type, b]
  rw [Finset.sum_comm]
  simp [a]

theorem grid_lower (D : Drawing (m+2) (n+2)) (hm : 0 < m) (hn : 0 < n) :
    Z (m+2) (n+2) ≤ count D := by
  obtain ⟨N,⟨M⟩⟩ := build D
  obtain ⟨x,y,p,σ,walk,sep,ord,cover⟩ := Harborth.Bip.convert M
  let B (e d : Cell m n) := decide (Indep e d ∧ number (p e) (p d) % 2 = 1)
  have sym (e d) : B e d = B d e := by
    simp only [B,Indep,number_symm (p e) (p d),ne_comm (a := e.1),ne_comm (a := e.2)]
    exact decide_eq_decide.mpr Iff.rfl
  obtain ⟨c,X,hh,hc⟩ := enumerate F B sym (fun _ _ h => (of_decide_eq_true h).1)
  let R (e d) := interaction F (p e) (p d)
  have cross (e d) (h : Free e d) : R e d = Support.hits F X e d := by
    rw [hh,show R e d = _ from interaction_eq F (sep e d h),odd_cast]
    simp [B, show Indep e d from h]
  have order (i j k) (h : j ≠ k) : R (i,j) (i,k) =
      if (σ i).symm j < (σ i).symm k then 1 else 0 := by
    simpa [R] using (ord i j k h).value F
  have data : Data (lab m n) X := by
    refine ⟨σ,?_⟩
    intro A bal col
    rw [← decompose X σ A R cross order col]
    exact Ribbon.contraction (src := fun e : Cell m n => Sum.inl e.1)
      (dst := fun e => Sum.inr e.2) (Sum.elim x y) p walk A
      (fun e => balanced_cycle _ (fun i => bal.2.2.1 i e) (fun j => bal.2.2.2 j e))
      (fun e => balanced_cycle _ (fun i => bal.1 i e) (fun j => bal.2.1 j e))
  apply (lower data hm hn).trans
  rw [← Nat.mul_div_cancel_left c (by decide : 0 < 2), ← hc]
  apply Nat.div_le_div_right
  refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun d _ => ?_
  split
  · next a =>
      obtain ⟨f,odd⟩ := of_decide_eq_true a
      have meet : Harborth.Bip.meet D e d := by
        refine ⟨f,fun hd => ?_⟩
        have z : number (p e) (p d) = 0 := by
          apply Arc.no_hits
          intro s hs t ht
          obtain ⟨i,rfl⟩ := cover e s hs
          obtain ⟨j,rfl⟩ := cover d t ht
          exact M.far e d f hd i j
        simp [z] at odd
      rw [if_pos meet]
  · exact Nat.zero_le _

theorem exact_formula (m n : ℕ) : cr m n = Z m n ∧ Upper.rectilinear 0 m n = Z m n := by
  have eq : cr m n = Z m n := by
    apply IsLeast.csInf_eq
    refine ⟨attained m n,?_⟩
    rintro _ ⟨D,rfl⟩
    by_cases a : m ≤ 2
    · interval_cases m <;> simp [Z,z]
    by_cases b : n ≤ 2
    · interval_cases n <;> simp [Z,z]
    obtain ⟨i,rfl⟩ : ∃ i, m = i+2 := ⟨m-2,by omega⟩
    obtain ⟨j,rfl⟩ : ∃ j, n = j+2 := ⟨n-2,by omega⟩
    exact grid_lower D (by omega) (by omega)
  exact ⟨eq,rectilinear_eq_of_lower eq.ge⟩

#print axioms grid_lower
#print axioms exact_formula
end Harborth.Bip
