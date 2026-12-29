import OrderFreeAxis

/-! The rank compression in Theorem 8 of card #200.
The index order on the two axes is opposite. The missing diagonal blocks
come from Lemma 7, and symmetry recovers the reverse order. -/
namespace Harborth.OrderFree
open Finset
noncomputable section
variable {K : Type} [Field K] {N M d b : ℕ}

def poly (u : Fin N → K) (π : Mat K d) (i : Fin d) (a : Fin N) : K :=
  ∑ j, π i j * u a ^ j.val

structure FourLinear (B : (Fin N → K) → (Fin M → K) → (Fin N → K) → (Fin M → K) → K) : Prop where
  add1 : ∀ x x' y z t, B (x+x') y z t = B x y z t + B x' y z t
  smul1 : ∀ (c : K) x y z t, B (c • x) y z t = c * B x y z t
  add2 : ∀ x y y' z t, B x (y+y') z t = B x y z t + B x y' z t
  smul2 : ∀ (c : K) x y z t, B x (c • y) z t = c * B x y z t
  add3 : ∀ x y z z' t, B x y (z+z') t = B x y z t + B x y z' t
  smul3 : ∀ (c : K) x y z t, B x y (c • z) t = c * B x y z t
  add4 : ∀ x y z t t', B x y z (t+t') = B x y z t + B x y z t'
  smul4 : ∀ (c : K) x y z t, B x y z (c • t) = c * B x y z t

private theorem monomial_zero {u : Fin N → K} {π : Mat K d}
    (diag : ∀ i, π i i = 1) (tri : ∀ i j, i < j → π i j = 0)
    (f : (Fin N → K) → K) (add : ∀ x y, f (x+y) = f x + f y)
    (smul : ∀ (c : K) x, f (c • x) = c * f x)
    (zero : ∀ i, f (poly u π i) = 0) (i : Fin d) :
    f (fun a => u a ^ i.val) = 0 := by
  let F : (Fin N → K) →ₗ[K] K := { toFun := f, map_add' := add, map_smul' := smul }
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have eq : poly u π i = ∑ j, π i j • (fun a => u a ^ j.val) := by
      funext a
      simp [poly,Finset.sum_apply]
    have zi : F (poly u π i) = 0 := zero i
    rw [eq,map_sum, sum_eq_single_of_mem i (mem_univ _)] at zi
    · rwa [diag,one_smul] at zi
    · intro j _ ne
      rw [map_smul,smul_eq_mul]
      rcases ne.lt_or_gt with h|h
      · exact mul_eq_zero_of_right _ (ih j h)
      · rw [tri i j h,zero_mul]

theorem FourLinear.transfer
    {B : (Fin N → K) → (Fin M → K) → (Fin N → K) → (Fin M → K) → K}
    (lin : FourLinear B) {u : Fin N → K} {s : Fin M → K}
    {π : Mat K d} {θ : Mat K b}
    (piDiag : ∀ i, π i i = 1) (piTri : ∀ i j, i < j → π i j = 0)
    (thDiag : ∀ i, θ i i = 1) (thTri : ∀ i j, i < j → θ i j = 0)
    (sym : ∀ r k w l, B (poly u π r) (poly s θ k) (poly u π w) (poly s θ l) =
                        B (poly u π w) (poly s θ l) (poly u π r) (poly s θ k))
    (gap : ∀ r k w l, r < w → k < l →
      B (poly u π r) (poly s θ k) (poly u π w) (poly s θ l) = 0)
    (keep : ∀ r k w l, r ≤ w → l ≤ k →
      B (poly u π r) (poly s θ k) (poly u π w) (poly s θ l) = 0)
    (r w : Fin d) (k l : Fin b) :
    B (fun i => u i ^ r.val) (fun p => s p ^ k.val)
      (fun j => u j ^ w.val) (fun q => s q ^ l.val) = 0 := by
  have all (i p j q) : B (poly u π i) (poly s θ p) (poly u π j) (poly s θ q) = 0 := by
    by_cases a : i ≤ j ∧ q ≤ p
    · exact keep i p j q a.1 a.2
    by_cases b : j ≤ i ∧ p ≤ q
    · exact (sym i p j q).trans (keep j q i p b.1 b.2)
    by_cases c : i < j
    · exact gap i p j q c (by omega)
    exact (sym i p j q).trans (gap j q i p (by omega) (by omega))
  let y := fun p => s p ^ k.val
  let z := fun j => u j ^ w.val
  let t := fun q => s q ^ l.val
  refine monomial_zero (u:=u) piDiag piTri (fun a => B a y z t)
    (fun a a' => lin.add1 a a' y z t) (fun c a => lin.smul1 c a y z t) ?_ r
  intro i
  let X := poly u π i
  refine monomial_zero (u:=s) thDiag thTri (fun a => B X a z t)
    (fun a a' => lin.add2 X a a' z t) (fun c a => lin.smul2 c X a z t) ?_ k
  intro p
  let Y := poly s θ p
  refine monomial_zero (u:=u) piDiag piTri (fun a => B X Y a t)
    (fun a a' => lin.add3 X Y a a' t) (fun c a => lin.smul3 c X Y a t) ?_ w
  intro j
  let Z := poly u π j
  exact monomial_zero (u:=s) thDiag thTri (B X Y Z)
    (lin.add4 X Y Z) (fun c => lin.smul4 c X Y Z) (all i p j) l

#print axioms FourLinear.transfer
end
end Harborth.OrderFree
