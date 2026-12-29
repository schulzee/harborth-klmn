import ThreeOdd47TransferPhi

/-! R96 (9.5) and Lemma 9.4, case 1. -/
namespace Harborth.ThreeOdd47.Slot.Transfer
open MvPolynomial
noncomputable section
variable {a b : ℕ} {P Q : Pred} {f g : Poly a b}

open Index Finset First
variable {G : B1 a b 1} {S : System a b}

def delta (e g y t : ℕ) : Poly a b := mono e y g t + mono g y e t

theorem delta_step (e g y t : ℕ) :
    (delta (e+1) g y t : Poly a b) =
      xi * mono g y e t + mono 1 0 0 0 * delta e g y t := by
  simp [delta,mono,pow_succ,xi]
  ring_nf
  simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]

theorem delta_kill {i e g y t u v : ℕ} (he : g ≤ e)
    (h : ∀ x s, x+s+1 = e+g+u → s < e → u ≤ x → g ≤ s →
      phi G S ⟨i,x,y+v,s,t⟩ = 0) :
    M G (delta e g y t * (mono u v 0 0 * S.r i)) = 0 := by
  induction e,he using Nat.le_induction generalizing u with
  | base => simp [delta,CharTwo.add_self_eq_zero]
  | succ e he ih =>
    rw [delta_step,add_mul,map_add]
    have k := ih (u:=u+1) (by intros; apply h <;> omega)
    have l := h (g+u) e (by omega) (by omega) (by omega) (by omega)
    simp only [phi] at l
    convert congrArg₂ (· + ·) l k using 2
    · congr 1
      simp [mono,pow_add]; ring
    · congr 1
      simp [mono,pow_add]; ring
    · simp

theorem delta_peel {i e g y t u v : ℕ} (he : g ≤ e)
    (h : ∀ x s, x+s = e+g+u → s < e → u < x → g ≤ s →
      phi G S ⟨i,x,y+v,s,t⟩ = 0)
    (z : M G (delta (e+1) g y t * (mono u v 0 0 * S.r i)) = 0) :
    phi G S ⟨i,g+u,y+v,e,t⟩ = 0 := by
  have k := delta_kill (G:=G) (S:=S) (i:=i) (y:=y) (t:=t) (u:=u+1) (v:=v) he
    (by intros; apply h <;> omega)
  rw [delta_step,add_mul,map_add,show mono 1 0 0 0 * delta e g y t *
    (mono u v 0 0 * S.r i) = delta e g y t * (mono (u+1) v 0 0 * S.r i) by
      simp [mono,pow_add]; ring,k,add_zero] at z
  simp only [phi]
  convert z using 2
  simp [mono,pow_add]; ring

theorem shift_diag (H : DoneX G S) {i g y t : ℕ} (hi : i < a+b+1)
    (hg : g ≤ a) (hy : y ≤ b) (ht : t ≤ b)
    (kill : ∀ l, i < l → l < a+b+1 →
      M G (delta a g y t * (mono (l-i) l 0 0 * S.r l)) = 0) :
    M G (delta a g y t * (mono 0 i 0 0 * S.r i)) = 0 := by
  have h := H.2 i a le_rfl g hg t ht y hy
  change M G (delta a g y t * _) = 0 at h
  by_cases iz : i=0
  · subst i
    rw [shift_zero,shift_zero] at h
    simpa only [show (mono 0 0 0 0 : Poly a b) = 1 by simp [mono],one_mul,System.r] using h
  simp only [shift,if_neg iz,← sum_add_distrib,← smul_add,← mul_add,
    mul_sum,map_sum,mul_smul_comm,map_nsmul] at h
  rw [sum_eq_single i] at h
  · simpa [System.r] using h
  · intro l hl ne
    obtain ⟨r,u⟩ := mem_Ico.mp hl
    rw [← System.r,kill l (by omega) u]; simp
  · intro no
    exact (no (mem_Ico.mpr ⟨le_rfl,hi⟩)).elim

#print axioms shift_diag
#print axioms delta_peel
end
end Harborth.ThreeOdd47.Slot.Transfer
