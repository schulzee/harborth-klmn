import Even47Evaluation
namespace Harborth.Even47.Ordered
open Finset
noncomputable section
variable {a d : ℕ} (D : B1 a d)

def onBoth (J : Pair a d → K a d) :=
  ∑ z : Pair a d, scale z * algebraMap F (K a d) (D.R (.inl z.1) (.inl z.2)) * J z

theorem both (J : Pair a d → K a d) : onBoth D J =
    ∑ z ∈ crossings D, scale z * (J z + J z.swap) := by
  let f (z : Pair a d) := if z.1.1 < z.2.1 ∧ z.1.2 ≠ z.2.2 ∧
    D.R (.inl z.1) (.inl z.2) = 1 then scale z * J z.swap else 0
  simp only [crossings,mul_add,sum_add_distrib,sum_filter]
  change _ = _ + ∑ z, f z
  rw [← Equiv.sum_comp (Equiv.prodComm (A a × A d) (A a × A d)) f,← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨⟨p,i⟩,⟨r,q⟩⟩ _
  simp only [Equiv.prodComm_apply,Prod.swap_prod_mk,f]
  by_cases e : p = r
  · simp [e,scale,CharTwo.add_self_eq_zero]
  by_cases g : i = q
  · simp [g,scale,CharTwo.add_self_eq_zero]
  have sym := D.separate (.inl (p,i)) (.inl (r,q)) (by simp [ends,Ne.symm e,Ne.symm g])
  have bits : ∀ z : F, z = 0 ∨ z = 1 := by decide
  rcases bits (D.R (.inl (r,q)) (.inl (p,i))) with h|h
  · simp [sym,h]
  rcases lt_or_gt_of_ne e with u|u <;> simp [sym,h,g,Ne.symm g,u,not_lt.mpr u.le,scale] <;> ring_nf <;> simp

theorem eval_pair (f g : Domain D) :
    pairing D (evaluation D f) (evaluation D g) =
    onBoth D (fun z => value D z f * value D z.swap g) := by
  rw [both,← sum_attach]
  simp [pairing,evaluation]

#print axioms eval_pair
end
end Harborth.Even47.Ordered
