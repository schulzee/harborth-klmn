import KTwoInterpolation
import BipCorollary
/-! The singleton part identifies one row vertex with one column vertex.
In a Lagrange basis this removes precisely the coefficients supported at
the distinguished pair of nodes in the first two variables. -/
namespace Harborth.TripArc.One
open Harborth.Two Harborth.MainConjecture Module
open Polynomial Harborth.Paper1
noncomputable section
variable {K : Type} [Field K] {m n : ℕ}

abbrev Side (m : ℕ) := Fin ((m-1)/2+1)
def cut (m n : ℕ) (p : Side m × Side n) : Grid m × Grid n := ((0,p.1),(0,p.2))
def projection (K : Type) [Field K] (m n : ℕ) := LinearMap.funLeft K K (cut m n)
abbrev Space (K : Type) [Field K] (m n : ℕ) := LinearMap.ker (projection K m n)

theorem dimension (K : Type) [Field K] (hm : 0 < m) (hn : 0 < n) :
    finrank K (Space K m n) = H 1 (m+1) (n+1) := by
  have onto : Function.Surjective (projection K m n) :=
    LinearMap.funLeft_surjective_of_injective K K _ (by
      rintro ⟨i,j⟩ ⟨k,l⟩ h
      simpa [cut] using h)
  have eq := (projection K m n).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr onto, finrank_top, finrank_pi, finrank_pi,
    Fintype.card_prod, Fintype.card_prod, grid_card m hm, grid_card n hn] at eq
  have card (d : ℕ) (hd : 0 < d) : Fintype.card (Side d) = (d+1)/2 := by
    simp only [Side,Fintype.card_fin]
    omega
  rw [card m hm, card n hn] at eq
  rw [Bip.one_formula]
  unfold Space Z
  exact Nat.eq_sub_of_add_eq (by rw [add_comm]; exact eq)

def Slice (L : Labels K m n) (p : T K n) := ∀ y v, value p (L.x 0) (L.w 0) y v = 0

open Harborth.Two.Interpolation

/-- For arbitrary distinct labels, the coefficient space embeds linearly
    into tables of the required bidegrees satisfying the slice constraint. -/
theorem spaceEmbed (L : Labels K m n) :
    ∃ F : Space K m n →ₗ[K] T K n, Function.Injective F ∧
      ∀ p, Bounded m (F p) ∧ Slice L (F p) := by
  obtain ⟨a, ha, a0⟩ := subnodes (d := m/2) (by omega) L.x L.hx 0
  obtain ⟨b, hb, b0⟩ := subnodes (d := (m-1)/2) (by omega) L.x L.hx 0
  obtain ⟨c, hc, c0⟩ := subnodes (d := n/2) (by omega) L.w L.hw 0
  obtain ⟨d, hd, d0⟩ := subnodes (d := (n-1)/2) (by omega) L.w L.hw 0
  obtain ⟨F,inj,bd,_,expand⟩ := interpolate (Space K m n) ha hb hc hd
  refine ⟨F,inj,fun p => ⟨bd p,?_⟩⟩
  · intro y v
    rw [expand, ← a0, ← c0]
    apply Finset.sum_eq_zero
    rintro ⟨⟨i,j⟩,k,l⟩ _
    by_cases h : i = 0
    · subst i
      by_cases g : k = 0
      · subst k
        have z : p.val ((0,j),(0,l)) = 0 := congrFun p.property (j,l)
        rw [z,zero_mul]
      · simp [lag_node hc, Ne.symm g]
    · simp [lag_node ha, Ne.symm h]

#print axioms dimension
#print axioms spaceEmbed
end
end Harborth.TripArc.One
