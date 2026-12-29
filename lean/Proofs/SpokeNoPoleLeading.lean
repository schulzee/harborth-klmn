import SpokeNoPoleBridge
import SpokeBasisEnd

/-! The maximum order of an actual nonzero leading coefficient. Resolve the
L=0 branch before any test on positive poles is used. -/
namespace Harborth.BasePaper.Spoke
open Harborth.ParallelSmallOdd Pencil Coupled Finset
noncomputable section
variable {K : Type} [Field K] {a d h m n : ℕ}
    (G : Grid K (2*a+1) (2*d)) (z : Fin (2*h+1) → K)
    (D : TripArc.Stars (2*a+1) (2*d) (2*h+1))
    (F : PolyMat K a d h)

lemma fixed_obstruction (bad : ¬ Joint (generic (2*a+1) (2*d) (2*h+1)) D a d h) :
    PolyZero D (termGrid (2*a+1) (2*d) (2*h+1)) (centers (2*a+1) (2*d) (2*h+1)) := by
  let cp := spoke_charTwo (2*a+1) (2*d) (2*h+1)
  obtain ⟨L,hs,ht,hw,hl⟩ := lift_spoke D bad
  obtain ⟨scale,ev⟩ := Pencil.spoke_sample (termGrid _ _ _) (centers _ _ _) L hs ht hw
  exact clear_obstruction D _ _ L hl scale ev

lemma U_symm (sy : ∀ i j, F i j = F j i) (n : ℕ) (p q : Index a d h) :
    U F n p q = U F n q p := by
  simp only [U,sy p q,add_comm (h-p.k)]

structure Highest (A : MatrixU K a d h) (L : ℕ) : Prop where
  positive : 0 < L
  bound : L ≤ h
  support : ∀ p q, A p q ≠ 0 → h ≤ p.k + L ∧ h ≤ q.k + L
  witness : ∃ p q, A p q ≠ 0 ∧ p.k + L = h

namespace NoPole

theorem leading [CharP K 2] [Infinite K] (ha : 0 < a) (hd : 0 < d)
    (nz : ∀ r, G.w r ≠ 0) (red : Reduction G D)
    (van : Vanish G z D F) (sy : ∀ i j, F i j = F j i)
    (ord : Orders F m n) (strict : n < m)
    (terminal : (∀ p q, U F n p q ≠ 0 → h ≤ p.k) → Terminal G D (U F n) 0) :
    ∃ L, Highest (U F n) L ∧ L + (m-n) ≤ min a d := by
  classical
  let S := univ.filter (fun e : Index a d h × Index a d h => U F n e.1 e.2 ≠ 0)
  have ne : S.Nonempty := by
    obtain ⟨p,q,e⟩ := ord.grid_ne
    exact ⟨(p,q),mem_filter.mpr ⟨mem_univ _,e⟩⟩
  obtain ⟨⟨p,q⟩,mem,least⟩ := exists_min_image S (fun e => e.1.k) ne
  have lower (i j) (e : U F n i j ≠ 0) : p.k ≤ i.k :=
    least (i,j) (mem_filter.mpr ⟨mem_univ _,e⟩)
  have both (i j) (e : U F n i j ≠ 0) : p.k ≤ i.k ∧ p.k ≤ j.k :=
    ⟨lower i j e,lower j i (by rw [U_symm F sy n j i]; exact e)⟩
  have nz' : U F n p q ≠ 0 := (mem_filter.mp mem).2
  have hp : p.k < h := by
    by_contra! bad
    have supp (i j) (e : U F n i j ≠ 0) : h ≤ i.k ∧ h ≤ j.k :=
      ⟨bad.trans (both i j e).1,bad.trans (both i j e).2⟩
    exact unsupported G D (U F n) ha hd nz red ord.grid_ne
      (fun i j e => by have := ord.support strict e; omega)
      (grid_lead G z D F van n) (terminal (fun i j e => (supp i j e).1)) supp
  refine ⟨h-p.k,⟨by omega,by omega,?_,p,q,nz',by omega⟩,(ord.pole_bound strict nz' hp).2⟩
  intro i j e
  obtain ⟨u,v⟩ := both i j e
  omega

#print axioms leading
end NoPole
end
end Harborth.BasePaper.Spoke
