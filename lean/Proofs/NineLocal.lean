import NineLocalLimit
import NineCollision
import NineMatch
import NineRoot

/-! K567 §8. The affine tests have two multipliers and exclude any two
disjoint edges. In the quadratic tests three disjoint edges force one
common target. Both results permit one omitted target. -/
namespace Harborth.EvenStage.Nine
noncomputable section
variable {K ι : Type} [Field K] [CharP K 2] [Algebra (ZMod 2) K]
set_option maxHeartbeats 2200000

theorem local_affine (u : Ix → K) (ind : AlgebraicIndependent (ZMod 2) u)
    (M : ι → Mask) (O : Finset Ix) (ho : O.card ≤ 1) (δ : ℕ) (Q : Fin 2 → K)
    (ne : Q ≠ 0) (h : ∀ k, Kernel u (M k) O δ Q) : ∃ i, ∀ k, Gauge (M k) {i} O := by
  apply affine ho
  rintro ⟨a,b,c,d,f,g,ac,ad,bc,bd⟩
  let L : Fin 2 → Ix := ![a,c]
  let R : Fin 2 → Ix := ![b,d]
  have hl : Function.Injective L := by
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact fun _ => rfl | exact fun e => (ac e).elim |
      exact fun e => (ac e.symm).elim
  have hr : Function.Injective R := by
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact fun _ => rfl | exact fun e => (bd e).elim |
      exact fun e => (bd e.symm).elim
  have sep : ∀ i j, L i ≠ R j := by
    intro i j
    fin_cases i <;> fin_cases j <;> first | exact f.1 | exact ad | exact bc.symm | exact g.1
  let P : Limit.Pairs 2 := ⟨L,R,hl,hr,sep⟩
  have edge : ∀ i, Edge M O (P.L i) (P.R i) := by intro i; fin_cases i; exact f; exact g
  obtain ⟨c,nc,aff⟩ := P.relation ind ho δ Q ne h 0 1 (by decide)
  obtain ⟨shape,rest⟩ := P.shape ind.injective
  exact two_false ho P.L P.R P.hl P.hr P.sep edge (P.endPt u)
    (by simpa only [Limit.Pairs.endPt,P.left] using shape)
    (by simpa only [Limit.Pairs.endPt,P.left] using rest) c nc aff

theorem local_quadratic (u : Ix → K) (ind : AlgebraicIndependent (ZMod 2) u)
    (M : ι → Mask) (O : Finset Ix) (ho : O.card ≤ 1) (δ : ℕ) (Q : Fin 3 → K)
    (ne : Q ≠ 0) (h : ∀ k, Kernel u (M k) O δ Q) :
    (∃ S : Finset Ix, S.card ≤ 2 ∧ ∀ k, Gauge (M k) S O) ∨
      (∃ t, t ∉ O ∧ ∀ k, Gauge (M k) ∅ (insert t O)) := by
  apply quadratic ho
  rintro a b c d e f ⟨g,i,j,⟨ac,ad,bc,bd⟩,⟨ae,af,be,bf⟩,⟨ce,cf,de,df⟩⟩
  let L : Fin 3 → Ix := ![a,c,e]
  let R : Fin 3 → Ix := ![b,d,f]
  have hl : Function.Injective L := by
    intro i j
    fin_cases i <;> fin_cases j <;> first
      | exact fun _ => rfl
      | exact fun e => (ac e).elim
      | exact fun e => (ac e.symm).elim
      | exact fun e => (ae e).elim
      | exact fun e => (ae e.symm).elim
      | exact fun e => (ce e).elim
      | exact fun e => (ce e.symm).elim
  have hr : Function.Injective R := by
    intro i j
    fin_cases i <;> fin_cases j <;> first
      | exact fun _ => rfl
      | exact fun e => (bd e).elim
      | exact fun e => (bd e.symm).elim
      | exact fun e => (bf e).elim
      | exact fun e => (bf e.symm).elim
      | exact fun e => (df e).elim
      | exact fun e => (df e.symm).elim
  have sep : ∀ p q, L p ≠ R q := by
    intro p q
    fin_cases p <;> fin_cases q <;> first
      | exact g.1 | exact i.1 | exact j.1 | exact ad | exact af | exact bc.symm
      | exact be.symm | exact cf | exact de.symm
  let P : Limit.Pairs 3 := ⟨L,R,hl,hr,sep⟩
  have edge : ∀ p, Edge M O (P.L p) (P.R p) := by intro p; fin_cases p; exact g; exact i; exact j
  obtain ⟨v,nv,aff⟩ := P.relation ind ho δ Q ne h 0 1 (by decide)
  obtain ⟨shape,rest⟩ := P.shape ind.injective
  obtain ⟨t,ht⟩ := Nine.singleton ho P.L P.R P.hl P.hr P.sep edge (P.endPt u)
    (by simpa only [Limit.Pairs.endPt,P.left] using shape)
    (by simpa only [Limit.Pairs.endPt,P.left] using rest) v nv aff
  exact ⟨t,ht 0,ht 1,ht 2⟩

#print axioms local_affine
#print axioms local_quadratic
end
end Harborth.EvenStage.Nine
