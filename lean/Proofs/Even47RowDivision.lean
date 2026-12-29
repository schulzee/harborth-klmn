import Even47KeysResponse

namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path
noncomputable section
variable {a d i : ℕ} {J : Slot a d}

def totalBox (a d i : ℕ) (e : Powers) :=
  e.u+e.v+3 ≤ 2*d ∧ e.s+e.y+3+i ≤ 2*a

def sameRow (J : Slot a d) : Slot a d := fun b _ t r => J b r t r

theorem divide_atom {x y m n : ℕ}
    (h : totalBox a d i ⟨x,m,y,n⟩) :
    ∃ Q ∈ spanOf (totalBox a d (i+1)),
      mono ⟨x,m,y,n⟩ = wSlot a d * Q + sameRow (mono ⟨x,m,y,n⟩) := by
  induction m generalizing n with
  | zero =>
    refine ⟨0,Submodule.zero_mem _,?_⟩
    funext b p t r; simp [sameRow,mono]
  | succ m ih =>
    simp only [totalBox] at h
    obtain ⟨Q,hQ,eq⟩ := ih (n:=n+1) (by simp only [totalBox]; omega)
    refine ⟨mono ⟨x,m,y,n⟩ + Q, Submodule.add_mem _
      (mon_mem _ (by simp only [totalBox]; omega)) hQ,?_⟩
    funext b p t r
    have e := congrFun (congrFun (congrFun (congrFun eq b) p) t) r
    simp only [sameRow,mono,wSlot,Pi.add_apply,Pi.mul_apply,pow_succ] at e ⊢
    rw [mul_add (s p + s r),add_assoc,show u (a:=a) b ^ x * (s r ^ m * s r) * u t ^ y * s r ^ n = u b ^ x * s r ^ m * u t ^ y * (s r ^ n * s r) by ring,← e]
    ring_nf
    simp [CharTwo.two_eq_zero]

theorem divide_row (h : J ∈ spanOf (totalBox a d i)) :
    ∃ Q ∈ spanOf (totalBox a d (i+1)), J = wSlot a d * Q + sameRow J := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨⟨_,_,_,_⟩,he,rfl⟩ := hx
    exact divide_atom he
  | zero => exact ⟨0,Submodule.zero_mem _,by rw [mul_zero,zero_add]; rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨Q,hQ,eq⟩ := hx
    obtain ⟨R,hR,er⟩ := hy
    refine ⟨Q+R,Submodule.add_mem _ hQ hR,?_⟩
    rw [mul_add,show sameRow (x+y) = sameRow x + sameRow y from rfl,add_add_add_comm,← eq,← er]
  | smul c x _ hx =>
    obtain ⟨Q,hQ,eq⟩ := hx
    refine ⟨c • Q,Submodule.smul_mem _ c hQ,?_⟩
    rw [mul_smul_comm,show sameRow (c • x) = c • sameRow x from rfl,← smul_add,← eq]

#print axioms divide_row
end
end Harborth.Even47.Ordered
