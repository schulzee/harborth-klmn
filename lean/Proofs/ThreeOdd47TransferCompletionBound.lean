import ThreeOdd47TransferCompletionRec

/-! R96 (8.7): the completion stays inside the smaller box. -/
namespace Harborth.ThreeOdd47.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b i j : ℕ} {G : B1 a b 1} {S : System a b} {H : Lift G S ∨ Central G S}
variable {f g : Poly a b}

def outer (G : B1 a b 1) (S : System a b) : Pred := fun x y s t =>
  x≤a ∧ s≤a ∧ y≤b ∧ t≤b ∧ (¬ Lift G S → y<b)

def inner (G : B1 a b 1) (S : System a b) : Pred := fun x y s t =>
  x<a ∧ s<a ∧ y≤b ∧ t≤b ∧ (¬ Lift G S → y<b)

theorem d_outer (H : Lift G S ∨ Central G S) (i : ℕ) :
    py b (totalD S i) ∈ span a b (outer G S) := by
  by_cases h : Lift G S
  · apply span_map _ (D_mem H i)
    intro x y s t p
    rw [py,onMono_apply]
    apply mono_mem; unfold outer; grind
  have c := H.resolve_left h
  have k : coeffs S.A i ∈ span a b (fun x y s t => x<a ∧ y<b ∧ s<a ∧ t<b) := by
    apply Submodule.sum_mem
    intro l _
    apply nmem
    apply shift_mem (c.dimA l)
    intros; omega
  have z : coeffs S.B i = 0 := by simp [coeffs,c.dimB]
  rw [totalD,z,mul_zero,add_zero,show (X 1 : Poly a b) = mono 0 1 0 0 by simp [mono]]
  have l : (mono 0 1 0 0 : Poly a b) * coeffs S.A i ∈
      span a b (fun x y s t => x<a ∧ y≤b ∧ s<a ∧ t<b) := shift_mem k (by intros; omega)
  apply span_map _ l
  intro x y s t p
  rw [py,onMono_apply]
  apply mono_mem; unfold outer; omega

theorem outer_alt (h : f ∈ span a b (outer G S)) : alt f ∈ span a b (outer G S) := by
  refine Submodule.add_mem _ h ?_
  apply span_map rho.toLinearMap h
  intro x y s t k
  change rho (mono x y s t) ∈ _
  rw [rho_mono]
  exact mono_mem ⟨k.2.1,k.1,k.2.2⟩

theorem inner_div (h : xi * f ∈ span a b (outer G S)) : f ∈ span a b (inner G S) := by
  apply span_iff.mpr
  intro m hm
  have nz : f ≠ 0 := by rintro rfl; simp at hm
  have nx : (xi : Poly a b) ≠ 0 := left_ne_zero_of_mul wz_ne
  have k (i : Fin 4) (r : ℕ) (u : ∀ n : Fin 4 →₀ ℕ, outer G S (n 0) (n 1) (n 2) (n 3) →
      n i ≤ r) : degreeOf i (xi : Poly a b) + m i ≤ r := by
    refine le_trans (Nat.add_le_add_left
      (degreeOf_le_iff.mp (le_refl (degreeOf i f)) m hm) _) ?_
    rw [← degreeOf_mul_eq nx nz]
    exact degreeOf_le_iff.mpr fun n hn => u n (span_iff.mp h n hn)
  have dx := k 0 a (fun _ p => p.1)
  have ds := k 2 a (fun _ p => p.2.1)
  have dy := k 1 b (fun _ p => p.2.2.1)
  have dt := k 3 b (fun _ p => p.2.2.2.1)
  have one (i j : Fin 4) (hij : i ≠ j) :
      degreeOf i (X i + X j : Poly a b) = 1 := by
    have lt : degreeOf i (X j : Poly a b) < degreeOf i (X i : Poly a b) := by
      rw [degreeOf_X_of_ne hij,degreeOf_X_self]; decide
    rw [degreeOf_add_eq_of_degreeOf_lt lt,degreeOf_X_self]
  rw [xi,one 0 2 (by decide)] at dx
  rw [xi,add_comm (X 0),one 2 0 (by decide)] at ds
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  intro no
  obtain ⟨n,hn⟩ := support_nonempty.mpr (mul_ne_zero nx nz)
  have pos := (span_iff.mp h n hn).2.2.2.2 no
  have := k 1 (b-1) (fun _ p => Nat.le_sub_one_of_lt (p.2.2.2.2 no))
  omega

theorem patch_mem (v : ∀ r < i, Valid H r) : patch H i ∈ span a b (inner G S) := by
  induction i with
  | zero => rw [patch_zero]; exact Submodule.zero_mem _
  | succ i ih =>
    apply inner_div
    rw [patch_step (v i (by omega))]
    refine Submodule.add_mem _ (span_mono ?_ (ih (fun r hr => v r (by omega))))
      (outer_alt (d_outer H i))
    exact fun _ _ _ _ k => ⟨k.1.le,k.2.1.le,k.2.2⟩

#print axioms patch_mem

end
end Harborth.ThreeOdd47.Slot.First
