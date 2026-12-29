import OrderFreeSym
import Hankel
namespace Harborth.OrderFree
open Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2] [Algebra (ZMod 2) K] {N M n k : ℕ}

theorem compress (A : Axis N) (P : Axis M) (u : Fin N → K) (s : Fin M → K)
    (hN : N = 2*n) (hm : M = 2*n ∧ k = n ∨ M = 2*n+1 ∧ k = n+1)
    (hn : 2 ≤ n) (ha : A.side.card = n) (hp : P.side.card = k)
    (hu : AlgebraicIndependent (ZMod 2) u) (hs : AlgebraicIndependent (ZMod 2) s) :
    ∃ (π : Mat K n) (θ : Mat K k), ∀ c : Coeff K n,
      (∀ e f, Cross A P e f → eval u s c e f = 0) →
      (∀ r a w b, r ≤ w → b ≤ a → key A P u s (eval u s c)
        (poly u π r) (poly s θ a) (poly u π w) (poly s θ b) = 0) →
      ∀ (r w : Fin n) (a b : Fin k), key A P u s (eval u s c)
        (fun i => u i ^ r.val) (fun p => s p ^ a.val)
        (fun j => u j ^ w.val) (fun q => s q ^ b.val) = 0 := by
  obtain ⟨π,pd,pt,po⟩ := Hankel.orthogonal (d:=n) u hu A.side (by omega)
    (by rw [card_compl,Fintype.card_fin]; omega)
  obtain ⟨θ,td,tt,τ⟩ := Hankel.orthogonal (d:=k) s hs P.side (by omega)
    (by rw [card_compl,Fintype.card_fin]; omega)
  let X := tests A u π hu.injective pt po
  let Y := tests P s θ hs.injective tt τ
  refine ⟨π,θ,?_⟩
  intro c cross keep
  exact (key_four A P u s (eval u s c)).transfer (u:=u) (s:=s) pd pt td tt
    (key_sym X Y hN hm hn c cross) (key_gap X Y hN hm hn c) keep

#print axioms compress
end
end Harborth.OrderFree
