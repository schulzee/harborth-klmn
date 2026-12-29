import SpokeExtractTable
import SpokeExtractDivide
import SpokeEvenPairing
namespace Harborth.BasePaper.Spoke.Extract
open Harborth.ParallelSmallOdd Pencil Coupled NoPole Finset Polynomial
noncomputable section
variable {K : Type} [Field K] {a d h L m n : ℕ}
set_option maxHeartbeats 1600000

open Harborth.Upper
variable {G : Grid K (2*a+1) (2*d)} {D : TripArc.Stars (2*a+1) (2*d) (2*h+1)}
  {F : PolyMat K a d h} {z : Fin (2*h+1) → K}

structure Reduced (G : Grid K (2*a+1) (2*d)) (D : TripArc.Stars (2*a+1) (2*d) (2*h+1))
    (A : MatrixU K a d h) (φ : K →+* Fr K) (c : Fr K) (B : MatrixU K a d h)
    (L : ℕ) (J : Box K (d+L) (a+L)) : Prop where
  cn : c ≠ 0
  sy : ∀ p q, B p q = B q p
  act : Active L B
  supp : ∀ p q, B p q ≠ 0 → A p q ≠ 0
  coeff : ∀ p q, Red (c * φ (A p q) * scale K p * scale K q) (B p q)
  nz : J ≠ 0
  sym : Symm J
  cap : Support a d L J
  factor : ∀ u s v y, initial B u s v y = (u+v)*(s+y)*val J u s v y
  red : ∀ r i t j, Red (c * φ (Keys.gridVal A (G.t i) (G.s r) (G.t j) (G.s t)))
    (((G.s r)^a)⁻¹ * ((G.s t)^a)⁻¹ * initial B (G.t i) (G.s r) (G.t j) (G.s t))
  cross : ∀ p i q j, p ≠ q → i ≠ j → gridBits D p i q j = true →
    val J (G.t i) (G.s p) (G.t j) (G.s q) = 0

theorem reduced [Infinite K] [CharP K 2] (data : Data G D F m n L)
    (sy : ∀ p q, F p q = F q p) (van : Vanish G z D F)
    (hs : ∀ i, G.s i ≠ 0) (ht : ∀ j, G.t j ≠ 0)
    (φ : K →+* Fr K) (fs : ∀ i, φ (G.s i) = (δ K * cst K (G.s i))⁻¹)
    (ft : ∀ j, φ (G.t j) = cst K (G.t j)) :
    ∃ c B J, Reduced G D (U F n) φ c B L J := by
  obtain ⟨B,c,hc,nb,sb,sup,coef,rd⟩ := normalize (U F n) φ data.ord.grid_ne (U_symm F sy n)
  have act : Active L B := by
    intro p q e
    obtain ⟨hp,hq⟩ := data.high.support p q (sup p q e)
    have := data.ord.support data.strict (sup p q e)
    have := data.strict
    exact ⟨hp,hq,by omega⟩
  have red := fun r i t j => rd _ _ _ _ (ht i) (hs r) (ht j) (hs t) (ft i) (fs r) (ft j) (fs t)
  have zero (r i t j) (me : Meets D (.inl (r,i)) (.inl (t,j))) :
      val (table L B) (G.t i) (G.s r) (G.t j) (G.s t) = 0 := by
    have e : Keys.gridVal (U F n) (G.t i) (G.s r) (G.t j) (G.s t) = 0 :=
      grid_lead G z D F van n (r,i) (t,j) me
    have ez := (red r i t j).at_zero (by rw [e,map_zero,mul_zero])
    rw [table_val act]
    exact (mul_eq_zero.mp ez).resolve_left
      (mul_ne_zero (inv_ne_zero (pow_ne_zero _ (hs r))) (inv_ne_zero (pow_ne_zero _ (hs t))))
  have := data.bound
  have := data.strict
  obtain ⟨J,jn,js,jc,fac⟩ := extract (table L B) (by omega) (by omega) (table_ne act nb)
    (table_symm B sb) (table_caps act) G.hs G.ht
    (fun p i j => zero p i p j (.inl (fun e => e.1 rfl)))
    (fun i p q => zero p i q i (.inl (fun e => e.2.2.2 rfl)))
  refine ⟨c,B,J,hc,sb,act,sup,coef,jn,js,jc,?_,red,?_⟩
  · intro u s v y
    rw [← table_val act,fac]
  · intro p i q j pq ij bit
    have e := zero p i q j (gridBits_meets D p i q j bit)
    rw [fac] at e
    exact (mul_eq_zero.mp e).resolve_left
      (mul_ne_zero (add_ne (G.ht.ne ij)) (add_ne (G.hs.ne pq)))

#print axioms reduced
end
end Harborth.BasePaper.Spoke.Extract
