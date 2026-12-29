import BasePull
import BipExact

/-! The bipartite lower bound for polygonal drawings with one empty part.
The two nonempty shores give a complete grid, without any phantom cells. -/
namespace Harborth.BasePaper
open Harborth.Two Harborth.Two.GridModel Harborth.Ribbon Harborth.MainConjecture
open scoped Classical
noncomputable section
variable {l m n : ℕ}

private theorem balanced_cycle (z : Cell m n → F)
    (a : ∀ i, ∑ j, z (i,j) = 0) (b : ∀ j, ∑ i, z (i,j) = 0) :
    cycle (V := Row m ⊕ Row n) (fun e => .inl e.1) (fun e => .inr e.2) z := by
  intro v
  cases v <;> simp [Fintype.sum_prod_type, b]
  rw [Finset.sum_comm]
  simp [a]

private theorem empty_grid (P : PL 0 (m+2) (n+2)) (hm : 0 < m) (hn : 0 < n) :
    Z (m+2) (n+2) ≤ P.cr := by
  let L (i : Row m) : Upper.V 0 (m+2) (n+2) := .inr (.inl i)
  let T (j : Row n) : Upper.V 0 (m+2) (n+2) := .inr (.inr j)
  let x := P.pos ∘ L
  let y := P.pos ∘ T
  let p (e : Cell m n) := P.pieces (L e.1) (T e.2)
  have ne (i j) : Upper.color (L i) ≠ Upper.color (T j) := by simp [L,T,Upper.color]
  have walk (e : Cell m n) : Walk (x e.1) (y e.2) (p e) := P.path _ _ (ne _ _)
  have sep (e d : Cell m n) (h : Bip.Free e d) :
      ∀ s ∈ p e, ∀ t ∈ p d, Segment.Separate s t :=
    P.regular _ _ _ _ (ne _ _) (ne _ _) (by simp [L,h.1]) (by simp [L,T])
      (by simp [L,T]) (by simp [T,h.2])
  have rotation (i : Row m) : ∃ σ : Equiv.Perm (Row n), ∀ j k, j ≠ k →
      Pair (p (i,j)) (p (i,k)) (decide (σ.symm j < σ.symm k)) := by
    let o (j : Row n) := P.order (L i) (T j)
    have inj : Function.Injective o := by
      intro j k eq
      by_contra h
      exact P.distinct _ _ _ (ne i j) (ne i k) (by simp [T,h]) eq
    obtain ⟨σ,hσ⟩ := sortKey o inj
    refine ⟨σ,fun j k h => ?_⟩
    rw [show decide (σ.symm j < σ.symm k) = decide (o j < o k) from
      decide_eq_decide.mpr (hσ j k)]
    exact P.spokes _ _ _ (ne i j) (ne i k) (by simp [T,h])
  choose σ ord using rotation
  let B (e d : Cell m n) := decide (Bip.Indep e d ∧ number (p e) (p d) % 2 = 1)
  have sym (e d) : B e d = B d e := by
    simp only [B,Bip.Indep,number_symm (p e) (p d),ne_comm (a := e.1),ne_comm (a := e.2)]
    exact decide_eq_decide.mpr Iff.rfl
  obtain ⟨c,X,hh,hc⟩ := Bip.enumerate F B sym (fun _ _ h => (of_decide_eq_true h).1)
  let R (e d) := interaction F (p e) (p d)
  have cross (e d) (h : Bip.Free e d) : R e d = Support.hits F X e d := by
    rw [hh,show R e d = _ from interaction_eq F (sep e d h),odd_cast]
    simp [B, show Bip.Indep e d from h]
  have order (i j k) (h : j ≠ k) : R (i,j) (i,k) =
      if (σ i).symm j < (σ i).symm k then 1 else 0 := by
    simpa [R] using (ord i j k h).value F
  have data : Bip.Data (lab m n) X := by
    refine ⟨σ,?_⟩
    intro A bal col
    rw [← Bip.decompose X σ A R cross order col]
    exact Ribbon.contraction (src := fun e : Cell m n => Sum.inl e.1)
      (dst := fun e => Sum.inr e.2) (Sum.elim x y) p walk A
      (fun e => balanced_cycle _ (fun i => bal.2.2.1 i e) (fun j => bal.2.2.2 j e))
      (fun e => balanced_cycle _ (fun i => bal.1 i e) (fun j => bal.2.1 j e))
  apply (Bip.lower data hm hn).trans
  rw [← Nat.mul_div_cancel_left c (by decide : 0 < 2), ← hc]
  unfold PL.cr
  simp only [Fintype.sum_sum_type, Finset.univ_eq_empty, Finset.sum_empty, zero_add, add_zero]
  apply Nat.div_le_div_right
  refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun d _ => ?_
  change (if B e d then 1 else 0) ≤ number (p e) (p d)
  split
  · next h =>
    have odd : number (p e) (p d) % 2 = 1 := (of_decide_eq_true h).2
    omega
  · exact Nat.zero_le _

theorem PL.empty_lower (P : PL 0 m n) : H 0 m n ≤ P.cr := by
  by_cases a : m ≤ 2
  · interval_cases m <;> simp [H,z]
  by_cases b : n ≤ 2
  · interval_cases n <;> simp [H,z]
  obtain ⟨i,rfl⟩ : ∃ i, m = i+2 := ⟨m-2,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j, n = j+2 := ⟨n-2,by omega⟩
  simpa [H,Z,z] using empty_grid P (by omega) (by omega)

theorem ordinary_empty (h : l = 0 ∨ m = 0 ∨ n = 0) : ordinary l m n = H l m n := by
  apply IsLeast.csInf_eq
  constructor
  · obtain ⟨f,v,_,x,hf⟩ := Upper.witnessX l m n
    exact ⟨PL.ofStraight v x,(PL.straight_count v x).trans hf⟩
  · rintro _ ⟨P,rfl⟩
    rcases h with rfl|rfl|rfl
    · exact P.empty_lower
    · obtain ⟨Q,hQ⟩ := P.swap
      rw [H_comm_12,← hQ]
      exact Q.empty_lower
    · obtain ⟨Q,hQ⟩ := P.revParts
      rw [H_comm_13,← hQ]
      exact Q.empty_lower

#print axioms ordinary_empty
end
end Harborth.BasePaper
