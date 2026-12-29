import SpokeOnePack
import SpokeBasis
import ParallelSmallOddOrders

namespace Harborth.BasePaper.Spoke.One
open Harborth.ParallelSmallOdd Harborth.Paper1 Finset
noncomputable section
variable {K : Type} [Field K] {d h : ℕ}

abbrev Idx (d h : ℕ) := Index 1 d h
abbrev Mat (K : Type) (d h : ℕ) := Idx d h → Idx d h → K
def jj (p : Idx d h) : Fin (d+2) := ⟨p.j,by have := p.hj; omega⟩
def mid (F : Mat K d h) (r s : Fin (h+1)) := pack jj Index.k F r.val s.val
def side (F : Mat K d h) (r : Fin h) := pack jj Index.k F r.val (h+1)
def rev (F : Mat K d h) (r : Fin h) : Box K (d+1) := fun i j => side F r j i

lemma side_zero (F : Mat K d h) (z : side F = 0) (p q : Idx d h) (hp : p.k < h)
    (hq : h < q.k) : F p q = 0 := by
  have hq' : q.k = h+1 := by have := q.k_le; omega
  rw [← pack_entry jj Index.k F (fun _ _ hj hk => Index.ext (congrArg Fin.val hj) hk) p q,hq']
  exact congrFun (congrFun (congrFun z ⟨p.k,hp⟩) (jj p)) (jj q)

lemma rev_eval (F : Mat K d h) (x : K) (f g : ℕ → K) :
    vec _ f g (series (rev F) x) = vec _ g f (series (side F) x) := by
  simp only [vec_apply,series,Finset.sum_apply,Pi.smul_apply,rev]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm _ _ _

lemma eval_rev (F : Mat K d h) (x r s : K) :
    ev _ r s (series (rev F) x) = ev _ s r (series (side F) x) :=
  rev_eval F x (fun j => r^j) (fun j => s^j)

lemma mid_eval (F : Mat K d h) (r s x y : K) :
    ev _ r s (core (mid F) x y) = ∑ p, ∑ q, F p q * e0 p r x * e0 q s y := by
  unfold core series mid
  rw [contract₂]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  simp only [ev_apply,evalBiv_monoBiv,jj,e0,Nat.lt_succ_iff]
  by_cases a : p.k ≤ h <;> by_cases b : q.k ≤ h <;> simp [a,b]
  ring

end
end Harborth.BasePaper.Spoke.One
