import FourColumnInversion
import FourColumnInversionRibbon
import SpokeNoPole

namespace Harborth.BasePaper.Spoke.Four
open NoPole Harborth.ParallelSmallOdd Finset Harborth.FourColumn
noncomputable section
variable {K : Type} [Field K] [CharP K 2] [Infinite K] {a h m n : ℕ}
    (G : Grid K (2*a+1) 4) (D : TripArc.Stars (2*a+1) 4 (2*h+1))
    (F : PolyMat K a 2 h)

omit [CharP K 2] [Infinite K] in
lemma d1_form (A : I a h → I a h → K) (sp : Supported A) (r x y : K) :
    D1 A r y = Highest.form A 1 r x y := by
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  by_cases z : A p q = 0
  · simp [z]
  split
  · rename_i eq
    have := q.hk
    have := sp _ _ z
    rw [Highest.reduced,show min q.j 2 - (q.k-h) = 0 by omega,
      show q.k-h-(1+1) = 0 by omega]
    simp
  rfl

omit [Infinite K] in
lemma grid_meet (r i t j)
    (e : i = j ∨ r = t ∨ ribbon D K r i t j ≠ 0) :
    Pencil.Meets D (.inl (r,i)) (.inl (t,j)) := by
  by_cases h : Harborth.Upper.Separate (.inl (r,i) : Harborth.Upper.Edge (2*a+1) 4 (2*h+1)) (.inl (t,j))
  · right
    rcases e with a|a|e
    · exact (h.2.2.2 (by simp [Harborth.Upper.ends,a])).elim
    · exact (h.1 (by simp [Harborth.Upper.ends,a])).elim
    intro z
    exact e (by rw [ribbon,D.matrix_free h,z,Nat.cast_zero])
  · exact .inl h

set_option maxHeartbeats 1000000 in
theorem invert_data {z : Fin (2*h+1) → K}
    (φ : K →+* Fr K) (fs : ∀ i, φ (G.s i) = cst K (G.s i))
    (ft : ∀ j, φ (G.t j) = (δ K * cst K ((G.t j)⁻¹))⁻¹)
    (ns : ∀ i, G.s i ≠ 0) (nt : ∀ j, G.t j ≠ 0)
    (sy : ∀ p q, F p q = F q p) (van : Vanish (d:=2) G z D F)
    (data : Data (d:=2) G D F m n 1) :
    let u := fun j => (G.t j)⁻¹
    ∃ (J : NoPole.Tensor K a 2) (c : Fr K) (P : Coefs K a),
      Reduced (U F n) G.s G.t u φ c P J ∧ J ≠ 0 ∧ Low J ∧
      Diagonal G.s J ∧ Harborth.FourColumn.Sym G.s u J ∧ Cross G.s u (ribbon D K) J := by
  let u := fun j => (G.t j)⁻¹
  have hu : Function.Injective u := fun i j e => G.ht (inv_injective e)
  have sup : Supported (U F n) := data.sum_high
  have vert (i r) : D1 (U F n) (G.t i) (G.s r) = 0 := by
    rw [d1_form _ sup _ (G.t i),data.vertical nt]
  have zv (r i t j) (e : i=j ∨ r=t ∨ ribbon D K r i t j ≠ 0) :
      gridVal (U F n) (G.t i) (G.s r) (G.t j) (G.s t) = 0 :=
    grid_lead (d:=2) G z D F van n (r,i) (t,j) (grid_meet D _ _ _ _ e)
  obtain ⟨p,q,ne⟩ := data.ord.grid_ne
  have nz : U F n ≠ 0 := fun eq => ne (congrFun (congrFun eq p) q)
  obtain ⟨J,c,P,red,jn,low,d,sym,cross⟩ := invert φ _ nz sup (U_symm F sy n)
    G.s G.t u G.hs hu ns nt (fun i => inv_ne_zero (nt i)) G.diff fs ft vert
    (fun r i t j e => zv r i t j (e.imp_right Or.inl))
  exact ⟨J,c,P,red,jn,low,fun i j r => d i j (G.s r),fun r i t j => sym (u i) (G.s r) (u j) (G.s t),
    fun r i t j _ hij e => cross r i t j hij (zv r i t j (.inr (.inr e)))⟩

#print axioms invert_data
end
end Harborth.BasePaper.Spoke.Four
