import ThreeOdd47FirstDeriv
import ThreeOdd47TransferPhi

/-! R96 Step 9. Redistribute the y powers using the ordinary tail tests. -/
namespace Harborth.ThreeOdd47.Slot.First
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {S : System a b} {A B : Poly a b}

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

def Basic (G : B1 a b 1) (B : Poly a b) : Prop :=
  ∀ x y s t, x<a → y<b → s<a → t<b → M G (wz * B * mono x y s t) = 0

theorem basic_B (H : Lift G S ∨ Central G S) {l u v : ℕ} (hu : u ≤ l) (hv : v ≤ l) :
    Basic G (mono u v 0 0 * S.B.r l) := by
  intro x y s t hx hy hs ht
  rcases H with L|C
  · rw [show wz * (mono u v 0 0 * S.B.r l) * mono x y s t =
        wz * S.B.r l * (mono u v 0 0 * mono x y s t) by ac_rfl,mono_mul]
    exact L.vanB _ _ (mono_mem (by unfold testB; omega))
  · simp [Transfer.zero_tail S.B C.dimB l]

theorem basic_shift_B (H : Lift G S ∨ Central G S) (j : ℕ) : Basic G (shift S.B j) := by
  intro x y s t hx hy hs ht
  by_cases z : j = 0
  · simpa [z,mono] using basic_B H (l:=0) (u:=0) (v:=0) le_rfl le_rfl x y s t hx hy hs ht
  simp only [shift,if_neg z,mul_sum,sum_mul,map_sum,mul_smul_comm,smul_mul_assoc,map_nsmul]
  apply sum_eq_zero
  intro l _
  rw [basic_B H (Nat.sub_le l j) le_rfl x y s t hx hy hs ht,nsmul_zero]

set_option maxHeartbeats 800000 in
theorem exchange (hb : Basic G B) {e g h i : ℕ} (he : e ≤ a) (hg : g ≤ a)
    (hh : h ≤ b) (hi : i ≤ b) :
    M G ((mono e i g h + mono g i e h) * A + (mono e h g i + mono g h e i) * B) =
    M G ((mono e i g h + mono g i e h) * (A+B)) := by
  rw [mul_add,map_add,map_add]
  congr 1
  apply swap_pair (fun y t => M G ((mono e y g t + mono g y e t) * B)) _ hh hi
  intro y t hy ht
  apply CharTwo.add_eq_zero.mp
  rw [← map_add]
  have r := swap_pair (fun x s => M G ((mono x (y+1) s t + mono x y s (t+1)) * B))
    (n:=a) (by
      intro x s hx hs
      apply CharTwo.add_eq_zero.mp
      rw [← map_add]
      convert hb x y s t hx hy hs ht using 2
      simp only [wz,mono,pow_succ]; ring) he hg
  have z := CharTwo.add_eq_zero.mpr r
  rw [← map_add] at z
  apply Eq.trans _ z
  congr 1
  ring

theorem derivative_zero (hs : M G (xi * (mono 0 1 0 0 * A^2 + mono 0 0 0 1 * B^2)) = 0)
    (hb : Basic G B) :
    ∀ e ≤ a, ∀ g ≤ a, ∀ h ≤ b, ∀ i ≤ b,
      M G ((mono e i g h + mono g i e h) * (A+B)) = 0 := by
  intro e he g hg h hh i hi
  rw [← exchange hb he hg hh hi,derivative hs e he g hg h hh i hi]

theorem start_of_square (H : Lift G S ∨ Central G S)
    (hs : fold (col G) (X 2 * X 1 * S.J^2) =
      M G (xi * X 1 * (S.A.r 0)^2 + xi * X 3 * (S.B.r 0)^2)) : StartX G S := by
  have u : fold (col G) (mono 0 1 1 0 * S.J^2) =
      M G (xi * (mono 0 1 0 0 * (S.A.r 0)^2 + mono 0 0 0 1 * (S.B.r 0)^2)) := by
    simp only [mono,pow_one,pow_zero,one_mul,mul_one,mul_add,← mul_assoc]
    rw [mul_comm (X 1) (X 2)]
    exact hs
  intro e he g hg h hh i hi
  exact (derivative_eq u e he g hg h hh i hi).trans
    (exchange (by simpa using basic_shift_B H 0) he hg hh hi)

#print axioms derivative_zero
#print axioms start_of_square
end
end Harborth.ThreeOdd47.Slot.First
