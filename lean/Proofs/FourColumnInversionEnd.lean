import FourColumnInversionData
import FourColumnBoundary
import SpokeZero

/-! Section 6. Combine inversion, the boundary identities, and descent
on the ribbon matrix of the given good drawing. -/
namespace Harborth.BasePaper.Spoke
open NoPole Harborth.ParallelSmallOdd Harborth.FourColumn Pencil
noncomputable section
namespace Four
variable {K : Type} [Field K] [CharP K 2] [Infinite K] {a h m n : ℕ}
    (G : Grid K (2*a+1) 4) (D : TripArc.Stars (2*a+1) 4 (2*h+1))
    (F : PolyMat K a 2 h)

set_option maxHeartbeats 800000 in
theorem no_data {z : Fin (2*h+1) → K}
    (ha : 0 < a) (φ : K →+* Fr K) (fs : ∀ i, φ (G.s i) = cst K (G.s i))
    (ft : ∀ j, φ (G.t j) = (δ K * cst K ((G.t j)⁻¹))⁻¹)
    (ns : ∀ i, G.s i ≠ 0) (nt : ∀ j, G.t j ≠ 0)
    (sy : ∀ p q, F p q = F q p) (van : Vanish (d:=2) G z D F)
    (data : Data (d:=2) G D F m n 1) : False := by
  let u := fun j => (G.t j)⁻¹
  have hu : Function.Injective u := fun i j e => G.ht (inv_injective e)
  obtain ⟨J,c,P,red,jn,low,d,sym,cross⟩ := invert_data G D F φ fs ft ns nt sy van data
  have keys := boundary (G:=G) red D data.full data.grid data.sum_high nt
    (fun i => inv_ne_zero (nt i)) hu low ns 0
  exact jn (Harborth.FourColumn.descent ha rfl G.hs hu (ribbon_adj D)
    (ribbon_orthogonal D) (ribbon_orders D a ha rfl) low d sym cross keys)

end Four

set_option maxHeartbeats 800000 in
theorem four_valid (a h : ℕ) : Valid (2*a+1) 4 (2*h+1) a 2 h := by
  by_cases z : a = 0
  · subst a
    exact Spoke.singleton 2 h (by decide)
  intro D
  by_contra bad
  obtain ⟨F,m,n,L,sy,_,van,data⟩ := pole_of_failure (a:=a) (d:=2) D (by omega) (by decide) bad
  have le := data.bound
  have pos := data.high.positive
  have lt := data.strict
  have eq : L=1 := by omega
  subst L
  let := charTwo (2*a+1) 4 (2*h+1)
  let := Pencil.infinite (l:=2*a+1) (m:=4) (n:=2*h+1) (by omega)
  obtain ⟨φ,fs,ft,_⟩ := NoPole.delta_field_map (2*a+1) 4 (2*h+1)
  exact Four.no_data (grid a 2 h) D F (by omega) φ fs ft
    (generic _ _ _).ns (generic _ _ _).nt sy van data

theorem condition_four (a h : ℕ) : ConditionI (2*a+1) 4 (2*h+1) :=
  (condition_iff a h 2).mpr (four_valid a h).bc

#print axioms Four.no_data
#print axioms four_valid
#print axioms condition_four
end
end Harborth.BasePaper.Spoke
