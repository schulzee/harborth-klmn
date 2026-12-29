import TwoEven47DivisionTests

/-! R95 Lemma 8.2(b). At the last t-exponent shift the first term once
before applying the coefficient identity. The leftover is an ordinary test. -/
namespace Harborth.TwoEven47.Inject.Division
open Harborth.Even47 (B1 K A)
open MvPolynomial Finset
noncomputable section
variable {a b j : ℕ} {G : B1 a b} {T : Tail a b} {J f g : Poly a b}

theorem swap_pair {U : Type} {n : ℕ} (f : ℕ → ℕ → U)
    (step : ∀ x y, x < n → y < n → f (x+1) y = f x (y+1))
    {e g : ℕ} (he : e ≤ n) (hg : g ≤ n) : f e g = f g e := by
  have aux (d : ℕ) : ∀ x y, x+d ≤ n → y+d ≤ n → f (x+d) y = f x (y+d) := by
    induction d with
    | zero => intros; rfl
    | succ d ih =>
      intro x y hx hy
      rw [← Nat.add_assoc,step _ _ (by omega) (by omega),ih _ _ (by omega) (by omega),
        show y+1+d=y+(d+1) by omega]
  rcases le_total e g with h|h
  · simpa [Nat.add_sub_of_le h] using (aux (g-e) e e (by omega) (by omega)).symm
  · simpa [Nat.add_sub_of_le h] using aux (e-g) g g (by omega) (by omega)



set_option maxHeartbeats 700000 in
theorem move_mono (H : Regular G T) (r : ℕ) {x y s t : ℕ}
    (hx : x+1<a) (hs : s+1<a) (hy : y<b) (ht : t≤b) :
    M G (xi * shift T r * mono x y s t) =
    M G (xi * shift T (r+1) * (xi * mono x y s t)) := by
  have z (y t : ℕ) (ht : t<b) : M G (xi * coeffs T r * mono x y s t) = 0 := by
    have u : xi * coeffs T r ∈ span a b (fun _ _ s t => s≤a ∧ t<b) :=
      span_mul xi_mem (coeffs_mem H r) (by intros; omega)
    exact free_target G (span_mul u
      (mono_mem (P:=fun _ _ s t => s+1<a ∧ t<b) ⟨hs,ht⟩) (by intros; omega))
  have w (y t : ℕ) (ht : t<b) : M G (xi * shift T r * mono x y s t) =
      M G (xi * theta * next T r * mono x y s t) := by
    rw [step H r,mul_add,add_mul,map_add,z y t ht,zero_add,mul_assoc xi theta]
  rcases ht.eq_or_lt with h|h
  · have l : t = t-1+1 := by omega
    have e : M G (xi * shift T r * mono x y s t) =
        M G (xi * shift T r * mono x (y+1) s (t-1)) := by
      apply CharTwo.add_eq_zero.mp
      rw [← map_add]
      have m := shift_test (f:=mono x y s (t-1)) H r (mono_mem (by omega))
      apply Eq.trans _ m
      congr 1
      simp only [mono,pow_succ,wz,xi,show (X 3 : Poly a b)^t=X 3^(t-1)*X 3 by
        rw [← pow_succ,← l]]
      ring
    rw [e,w _ _ (by omega)]
    apply CharTwo.add_eq_zero.mp
    rw [← map_add]
    have m := shift_test (f:=mono (x+1) y s (t-1)) H (r+1) (mono_mem (by omega))
    rw [shift_next H] at m ⊢
    apply Eq.trans _ m
    congr 1
    simp only [theta,v,mono,pow_succ,wz,xi,show (X 3 : Poly a b)^t=X 3^(t-1)*X 3 by
      rw [← pow_succ,← l]]
    ring_nf
    simp [show (3 : Poly a b) = 1 by rw [show (3 : Poly a b) = 2+1 by ring,show (2 : Poly a b) = 0 from CharTwo.two_eq_zero,zero_add],show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]
  · rw [w _ _ h,shift_next H]
    apply CharTwo.add_eq_zero.mp
    rw [← map_add]
    have m := next_test (f:=mono x y (s+1) t) H r (mono_mem (by omega))
    apply Eq.trans _ m
    congr 1
    simp only [theta,v,mono,pow_succ,wz,xi]
    ring_nf
    simp [show (3 : Poly a b) = 1 by rw [show (3 : Poly a b) = 2+1 by ring,show (2 : Poly a b) = 0 from CharTwo.two_eq_zero,zero_add],show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]


theorem move (H : Regular G T) (r : ℕ) (f : Poly a b)
    (h : f ∈ span a b (fun x y s t => x<a ∧ s<a ∧ y<b ∧ t≤b)) :
    M G (shift T r * (f + rho f)) = M G (xi * shift T (r+1) * (f + rho f)) := by
  induction h using Submodule.span_induction with
  | mem f m =>
    obtain ⟨e,y,g,t,p,rfl⟩ := m
    rw [rho_mono]
    let F (x s : ℕ) := M G (shift T r * mono x y s t) +
      M G (xi * shift T (r+1) * mono x y s t)
    have q : F e g = F g e := by
      apply swap_pair (n:=a-1) F _ (by omega) (by omega)
      intro x s hx hs
      apply CharTwo.add_eq_zero.mp
      unfold F
      rw [add_add_add_comm,← map_add,← map_add,← mul_add,← mul_add,
        show (mono (x+1) y s t : Poly a b) + mono x y (s+1) t = xi * mono x y s t by
          simp [mono,xi,pow_succ]; ring,
        ← mul_assoc (shift T r),mul_comm (shift T r) xi,
        move_mono H r (by omega) (by omega) p.2.2.1 p.2.2.2,CharTwo.add_self_eq_zero]
    apply CharTwo.add_eq_zero.mp
    rw [mul_add,mul_add,map_add,map_add,add_add_add_comm]
    exact CharTwo.add_eq_zero.mpr q
  | zero => simp
  | add _ _ _ _ i k => rw [map_add,add_add_add_comm,mul_add,mul_add (xi * _),map_add,map_add,i,k]
  | smul _ _ _ i => rw [map_smul,← smul_add,mul_smul_comm,mul_smul_comm,map_smul,map_smul,i]

#print axioms move
end
end Harborth.TwoEven47.Inject.Division
