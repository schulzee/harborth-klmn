import SpokeStrictOrder
import SpokeBasisEnd
/-! §5. The maximal pole order exists and obeys the strict-order bound.
The last theorem starts with a failure of the projective Joint test. -/
namespace Harborth.BasePaper.Spoke
open Finset Pencil Harborth.ParallelSmallOdd
noncomputable section
variable {a d h m n L : ℕ} {K : Type} [Field K] {F : PolyMat K a d h}

def PoleOrder (F : PolyMat K a d h) (n L : ℕ) : Prop :=
  (∀ p q, U F n p q ≠ 0 → h-p.k ≤ L) ∧ (∃ p q, U F n p q ≠ 0 ∧ h-p.k = L)

theorem PoleOrder.lower (ord : PoleOrder F n L) (p q) (ne : U F n p q ≠ 0) : h ≤ p.k+L := by
  have := ord.1 p q ne
  omega

theorem Orders.pole (ord : Orders F m n) : ∃ L, PoleOrder F n L := by
  classical
  let S := (univ : Finset (Index a d h × Index a d h)).filter fun t => U F n t.1 t.2 ≠ 0
  obtain ⟨p,q,hpq⟩ := ord.grid_ne
  have ne : S.Nonempty := ⟨(p,q),mem_filter.mpr ⟨mem_univ _,hpq⟩⟩
  obtain ⟨⟨i,j⟩,hij,top⟩ := exists_max_image S (fun t => h-t.1.k) ne
  exact ⟨h-i.k,fun p q hx => top (p,q) (mem_filter.mpr ⟨mem_univ _,hx⟩),
    i,j,(mem_filter.mp hij).2,rfl⟩

theorem PoleOrder.bounds (pol : PoleOrder F n L) (ord : Orders F m n) (strict : n < m) :
    L ≤ h ∧ L ≤ n ∧ (0 < L → L+(m-n) ≤ min a d ∧ L < min a d) := by
  obtain ⟨p,q,ne,rfl⟩ := pol.2
  have hn : h-p.k+(h-q.k) ≤ n := by
    unfold U at ne; split at ne
    · assumption
    contradiction
  refine ⟨by omega,by omega,fun hp => ?_⟩
  have := ord.pole_bound strict ne (by omega)
  omega

theorem strict_obstruction (D : TripArc.Stars (2*a+1) (2*d) (2*h+1))
    (hd : 0 < d) (bad : ¬ Joint (generic (2*a+1) (2*d) (2*h+1)) D a d h) :
    ∃ (K : Type) (_ : Field K) (_ : CharP K 2) (_ : Infinite K)
      (G : Grid K (2*a+1) (2*d)) (z : Fin (2*h+1) → K)
      (F : PolyMat K a d h) (m n L : ℕ),
      (∀ i, G.s i ≠ 0) ∧ (∀ j, G.t j ≠ 0) ∧ Function.Injective z ∧
      (∀ i j, F i j = F j i) ∧ (∀ i, F i i = 0) ∧ Vanish G z D F ∧
      Orders F m n ∧ n < m ∧ PoleOrder F n L ∧
      L ≤ h ∧ L ≤ n ∧ (0 < L → L+(m-n) ≤ min a d ∧ L < min a d) := by
  obtain ⟨K,field,ch,inf,G,z,hs,ht,hz,F,ne,sym,diag,van⟩ := polynomial_obstruction D bad
  obtain ⟨m,n,ord⟩ := orders_exist ne
  obtain ⟨L,pol⟩ := ord.pole
  have lt := strict_order G z D F hd ht hz ord sym van
  exact ⟨K,field,ch,inf,G,z,F,m,n,L,hs,ht,hz,sym,diag,van,ord,lt,pol,pol.bounds ord lt⟩

#print axioms Orders.pole
#print axioms PoleOrder.bounds
#print axioms strict_obstruction
end
end Harborth.BasePaper.Spoke
