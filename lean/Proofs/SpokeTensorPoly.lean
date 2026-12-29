import SpokeBalanceMono
namespace Harborth.BasePaper.Spoke.NoPole
open Harborth.ParallelSmallOdd Harborth.Paper1 Finset
noncomputable section
variable {a d h : ℕ} {K : Type} [Field K]

def pol (p : Index a d h) (x y : K) :=
  x ^ (min p.j d - (p.k-h)) * y ^ (p.j-d) * (x+y)^(p.k-h)

lemma pol_gg (p : Index a d h) (hp : h ≤ p.k) {x y : K}
    (nx : x ≠ 0) (ny : x + y ≠ 0) : pol p x y = gg p x y := (gg_mono p hp nx ny).symm

lemma pol_diag [CharP K 2] (p : Index a d h) (hp : h ≤ p.k) (x : K) :
    pol p x x = if p.k = h then x^p.j else 0 := by
  rw [pol,CharTwo.add_self_eq_zero]
  split
  · next e => rw [e,Nat.sub_self,Nat.sub_zero,pow_zero,mul_one,← pow_add,
      show min p.j d + (p.j-d) = p.j by omega]
  · next ne => rw [zero_pow (by omega : p.k-h ≠ 0),mul_zero]

end
end Harborth.BasePaper.Spoke.NoPole
