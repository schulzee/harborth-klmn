import Even47ColumnMoment
namespace Harborth.Even47.Ordered
open Finset
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J : Slot a d} {ha : 0 < a}

/-- Proposition 9.24 in grid coordinates. -/
def AlternatingKernel (D : B1 a d) (ha : 0 < a) : Prop :=
  ∀ J ∈ W D ha, Vanish D J → rev J = J → (∀ i p, J i p i p = 0) → J = 0

theorem kernel_zero (aa : 2 ≤ a) (dd : 2 ≤ d) (alt : AlternatingKernel D ha)
    (h : J ∈ W D ha) (v : Vanish D J) : J = 0 := by
  have t : J + rev J = 0 := by
    refine alt _ (Submodule.add_mem _ h (reverse_W h)) ?_ ?_ ?_
    · intro i p q r hp hi e
      have u := D.separate (.inl (p,i)) (.inl (r,q)) (by simp [ends,Ne.symm hp,Ne.symm hi])
      change J i p q r + J q r i p = 0
      rw [v _ _ _ _ hp hi e,v _ _ _ _ hp.symm hi.symm (u.symm.trans e),add_zero]
    · exact add_comm (rev J) J
    · intro i p
      exact CharTwo.add_self_eq_zero _
  have sym : rev J = J := by
    funext i p q r
    apply Eq.symm
    rw [← sub_eq_zero,CharTwo.sub_eq_add]
    exact congrFun (congrFun (congrFun (congrFun t i) p) q) r
  exact alt J h v sym (diag_vanish aa dd h sym v)

theorem vanish_poly (ha : 0 < a) (f : Domain D) (e : evaluation D f = 0) :
    Vanish D (polynomial ha f) := by
  intro i p q r hp hi h
  rw [← value_poly ha f hp hi]
  rcases lt_or_gt_of_ne hp with u|u
  · let z : ↥(crossings D) := ⟨((p,i),(r,q)),mem_filter.mpr ⟨mem_univ _,u,hi,h⟩⟩
    exact congrFun (congrArg Prod.fst e) z
  · have t := D.separate (.inl (p,i)) (.inl (r,q)) (by simp [ends,Ne.symm hp,Ne.symm hi])
    let z : ↥(crossings D) := ⟨((r,q),(p,i)),mem_filter.mpr
      ⟨mem_univ _,u,hi.symm,t.symm.trans h⟩⟩
    exact congrFun (congrArg Prod.snd e) z

#print axioms kernel_zero
#print axioms vanish_poly
end
end Harborth.Even47.Ordered
