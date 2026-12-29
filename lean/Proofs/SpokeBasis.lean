import ParallelSmallOddLift
import PencilExtend
/-! The triangular indices of §4, in bijection with the projective
monomials after the exchange of the B and C pencils. -/
namespace Harborth.BasePaper.Spoke
open Pencil Harborth.ParallelSmallOdd
noncomputable section

@[ext] structure Index (a d h : ℕ) where
  j : ℕ
  k : ℕ
  hj : j ≤ a+d
  hk : k + (j-d) ≤ h + min j a
  deriving DecidableEq

variable {a d h : ℕ}
namespace Index
def mon (i : Index a d h) : Mon a d h := by
  obtain ⟨j,k,hj,hk⟩ := i
  exact ⟨(⟨h+j-(j-d+k),by omega⟩,⟨j-d+k,by omega⟩),by dsimp; omega⟩

def ofMon (m : Mon a d h) : Index a d h := by
  have hr : r m ≤ d+h := Nat.lt_succ_iff.mp m.val.1.isLt
  have hs : s m ≤ a+h := Nat.lt_succ_iff.mp m.val.2.isLt
  have ht : h ≤ r m + s m ∧ r m + s m ≤ a+d+h := m.property
  exact ⟨r m + s m - h, s m - (r m + s m - h - d), by omega,by omega⟩

def equiv (a d h : ℕ) : Index a d h ≃ Mon a d h where
  toFun := mon
  invFun := ofMon
  left_inv := by
    rintro ⟨j,k,hj,hk⟩
    ext <;> dsimp [ofMon,mon,r,s] <;> omega
  right_inv := by
    rintro ⟨⟨⟨x,hx⟩,⟨y,hy⟩⟩,ht⟩
    dsimp at ht
    apply Subtype.ext
    exact Prod.ext (Fin.ext (by dsimp [ofMon,mon,r,s]; omega))
      (Fin.ext (by dsimp [ofMon,mon,r,s]; omega))

instance : Fintype (Index a d h) := Fintype.ofEquiv _ (equiv a d h).symm
theorem k_le (i : Index a d h) : i.k ≤ h + a := by have := i.hk; omega
theorem high (i : Index 1 d h) (hi : h < i.k) : 1 ≤ i.j ∧ i.j ≤ d := by have := i.hk; omega
end Index

variable {K : Type} [Field K]
def e0 (i : Index a d h) (r z : K) := if i.k ≤ h then r ^ i.j * z ^ i.k else 0

/-- Horizontal spokes include a further harmless per-edge factor
(1+εz)^(a+d) to make their evaluations polynomial. -/
def e1 (i : Index a d h) (G : Grid K (2*a+1) (2*d)) (u : Fin (2*a+1) ⊕ Fin (2*d)) (z : K) :=
  if i.k ≤ h then
    ((Sum.elim (fun _ => a+d-i.j+(i.j-d)) (fun _ => i.j-d) u : ℕ) : K) *
      z * (G.w u ^ i.j * z ^ i.k)
  else if i.k = h+1 then G.w u ^ i.j * z ^ i.k else 0

def g0 (i : Index 1 d h) (t s : K) :=
  if i.k < h then 0 else if i.k = h then t ^ min i.j d * s ^ (i.j-d)
  else (t+s) * t ^ (i.j-1)

#print axioms Index.equiv
end
end Harborth.BasePaper.Spoke
