import Even47KeysInitial
namespace Harborth.Even47.Ordered
open Harborth.Even47.Path
noncomputable section
variable {a d p q e : ℕ} {D : B1 a d} {ha : 0 < a} {J : Slot a d}

/-- Moving one power between the column variables at fixed total degree. -/
theorem shift_key (h : J ∈ W D ha) (he : e < a) (hp : p < d) (hq : q < d) :
    H D (J * (mono ⟨p+1,e,q,a⟩ + mono ⟨p+1,e+1,q,a-1⟩)) =
    H D (J * (mono ⟨p,e,q+1,a⟩ + mono ⟨p,e+1,q+1,a-1⟩)) := by
  apply sub_eq_zero.mp
  rw [CharTwo.sub_eq_add,← map_add]
  refine Eq.trans (congrArg (H D) ?_) (key h (b:=0) (e:=⟨p,e,q,a-1⟩)
    (by simp only [keyRange];omega))
  funext i x y r
  simp only [Pi.mul_apply,Pi.add_apply,wz,mono,pow_succ]
  rw [show s (d:=d) r ^ a = s r ^ (a-1) * s r by
    rw [← pow_succ,Nat.sub_add_cancel ha]]
  ring

theorem shift_equal {p q : ℕ} (h : J ∈ W D ha) (he : e < a) (hp : p ≤ d) (hq : q ≤ d)
    (hle : q ≤ p) :
    H D (J * (mono ⟨p,e,q,a⟩ + mono ⟨p,e+1,q,a-1⟩)) =
    H D (J * (mono ⟨q,e,p,a⟩ + mono ⟨q,e+1,p,a-1⟩)) := by
  by_cases ht : q = p
  · subst q; rfl
  by_cases ht' : p = q+1
  · subst p; exact shift_key h he (by omega) (by omega)
  have t := shift_equal (p:=p-1) (q:=q+1) h he (by omega) (by omega) (by omega)
  have x := shift_key h he (p:=p-1) (q:=q) (by omega) (by omega)
  have y := shift_key h he (p:=q) (q:=p-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at x y
  exact x.trans (t.trans y)
termination_by p
decreasing_by omega

/-- L9.7 endpoint transport at stage zero, independent of the derivation step. -/
theorem response_endpoint (h : J ∈ W D ha) (he : e < a) (hp : p ≤ d) (hq : q < d) :
    H D (J * (mono ⟨p,e,q,a⟩ + mono ⟨q,e,p,a⟩)) =
    H D (J * (mono ⟨p,e+1,q,a-1⟩ + mono ⟨q,e+1,p,a-1⟩)) := by
  have t : H D (J * (mono ⟨p,e,q,a⟩ + mono ⟨p,e+1,q,a-1⟩)) =
      H D (J * (mono ⟨q,e,p,a⟩ + mono ⟨q,e+1,p,a-1⟩)) := by
    rcases le_total p q with hl|hl
    · exact (shift_equal h he hq.le hp hl).symm
    · exact shift_equal h he hp hq.le hl
  simp only [mul_add,map_add] at t ⊢
  apply sub_eq_zero.mp
  rw [CharTwo.sub_eq_add,add_add_add_comm,t,CharTwo.add_self_eq_zero]

#print axioms response_endpoint
end
end Harborth.Even47.Ordered
