import ThreeOdd47TransferGrade

/-! R96 equation (9.4). Pair the direct products about the middle index. -/
namespace Harborth.ThreeOdd47.Slot.Transfer
open MvPolynomial
noncomputable section
variable {a b : ℕ} {P Q : Pred} {f g : Poly a b}

open Finset
variable {G : B1 a b 1} {S : System a b} {i u w : ℕ}

theorem mirror {Z : Type} [CommRing Z] [CharP Z 2] (f : ℕ → Z) (i : ℕ)
    (h : ∀ j k, j+k+1 = 2*i → f j = f k) :
    ∑ j ∈ range (2*i), f j = 0 := by
  induction i generalizing f with
  | zero => simp
  | succ i ih =>
    rw [show 2*(i+1) = 2*i+1+1 by omega,sum_range_succ,sum_range_succ',
      ih (fun n => f (n+1)) (by intros; apply h; omega),
      zero_add,h 0 (2*i+1) (by omega),CharTwo.add_self_eq_zero]

theorem center {Z : Type} [CommRing Z] [CharP Z 2] (f : ℕ → Z) (i : ℕ)
    (h : ∀ j k, j+k = 2*i → f j = f k) :
    ∑ j ∈ range (2*i+1), f j = f i := by
  induction i generalizing f with
  | zero => simp
  | succ i ih =>
    rw [show 2*(i+1) = 2*i+1+1 by omega,sum_range_succ,sum_range_succ',
      ih (fun n => f (n+1)) (by intros; apply h; omega),
      add_assoc,h 0 (2*i+2) (by omega),CharTwo.add_self_eq_zero,add_zero]

def pair (S : System a b) (j k : ℕ) :=
  eta * S.A.r j * S.A.r k + X 3 * S.r j * S.r k

theorem pair_swap (S : System a b) (j k : ℕ) : pair S j k = pair S k j := by
  unfold pair; ring

theorem conv (S : System a b) (i : ℕ) :
    ∑ j ∈ range (2*i), (pair S (j+1) (2*i-(j+1)) + v * pair S (j+1) (2*i-j)) =
      pair S i i + pair S 0 (2*i) := by
  have h := center (fun k => pair S k (2*i-k)) i (by
    intro j k e; rw [show 2*i-j = k by omega,show 2*i-k = j by omega,pair_swap])
  rw [sum_range_succ',Nat.sub_zero,show 2*i-i=i by omega] at h
  rw [sum_add_distrib,mirror (fun j => v * pair S (j+1) (2*i-j)) i (by
    intro j k e; rw [show 2*i-j=k+1 by omega,show 2*i-k=j+1 by omega,pair_swap]),add_zero]
  rw [← h,add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem mixed_zero (H : Lift G S ∨ Central G S) (hu : u < i) (hw : w < i)
    {j k : ℕ} (hj : 0 < j) (hk : j+k=2*i) :
    M G (wz * L u w * S.B.r j * S.A.e k) = 0 := by
  rcases H with h|h
  · rw [show wz * L u w * S.B.r j * S.A.e k =
        wz * S.B.r j * (L u w * S.A.e k) by ac_rfl]
    apply h.vanB
    apply shift_mem (h.dimA k)
    unfold testB shapeA; intros; omega
  · simp [zero_tail S.B h.dimB]

theorem direct_term (H : Lift G S ∨ Central G S) (hu : u < i) (hw : w < i)
    {j k : ℕ} (hj : 0 < j) (hk : j+k=2*i) :
    F G S j (L u w * d S k) =
      M G (xi * L u w * (pair S j k + v * pair S j (k+1))) := by
  have e := mixed_zero H hu hw hj hk
  unfold F
  rw [← add_zero (M G _),← e,← map_add]
  congr 1
  unfold pair d System.r
  rw [S.A.recurs k,S.B.recurs k]
  unfold xi eta wz
  ring_nf
  simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero, show (4 : Poly a b) = 0 by rw [show (4 : Poly a b) = 2+2 by ring,CharTwo.add_self_eq_zero]]

theorem pair_self (S : System a b) (i : ℕ) :
    pair S i i = X 1 * (S.A.r i)^2 + X 3 * (S.B.r i)^2 := by
  unfold pair System.r eta
  ring_nf
  simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]

theorem pair_end (H : Lift G S ∨ Central G S) (hu : u < i) (hw : w < i) :
    M G (xi * L u w * pair S 0 (2*i)) = F G S 0 (L u w * W S (2*i)) := by
  have e : M G (wz * L u w * S.A.r (2*i) * S.B.r 0) = 0 := by
    rcases H with h|h
    · exact h.mixA _ _ _ (by omega) (by omega)
    · simp [zero_tail S.B h.dimB]
  unfold F
  rw [← add_zero (M G _),← e,← map_add]
  congr 1
  unfold pair System.r W xi eta wz
  ring_nf
  simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]

theorem direct : DirectGoal := by
  intro a b ha hb G S p h i u w hi hu hw hw'
  have k : ∑ j ∈ range (2*i), F G S (j+1) (L u w * d S (2*i-(j+1))) =
      M G (xi * L u w * (pair S i i + pair S 0 (2*i))) := by
    rw [← conv,mul_sum,map_sum]
    refine sum_congr rfl fun j hj => ?_
    have l := mem_range.mp hj
    rw [direct_term p.kind hu hw' (by omega) (by omega),
      show 2*i-(j+1)+1=2*i-j by omega]
  rw [k,mul_add,map_add,pair_end p.kind hu hw',pair_self,
    ← add_assoc]
  unfold sq
  rw [CharTwo.add_self_eq_zero,zero_add]

#print axioms direct
end
end Harborth.ThreeOdd47.Slot.Transfer
