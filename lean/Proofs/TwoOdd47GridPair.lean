import TwoOdd47GridTests
namespace Harborth.TwoOdd47
open Finset Harborth.ThreeOdd47 Harborth.ThreeOdd47.Slot
open Harborth.ThreeOdd47.Slot.Lim (diagA diagB)
noncomputable section
variable {a b i j k g h : ℕ} {G : B1 a b 1} {S T : Tail a b}
set_option maxHeartbeats 1400000

open MvPolynomial
theorem v_rotate (L : Poly a b) (N U D V : ℕ → Poly a b) (m n : ℕ)
    (start : U 0 = N 0) (step : ∀ m, U (m+1) = N (m+1) + v * U m)
    (step' : ∀ n, V (n+1) = D (n+1) + v * V n)
    (left : ∀ i n, M G (U i * (L * D n)) = 0)
    (right : ∀ i ≤ m, ∀ n, M G (V n * (L * N i)) = 0) :
    M G (U m * (L * (v * V n))) = 0 := by
  have eq := Lim.rotate L N U D V m start step step' left right (n+1)
  rwa [step',mul_add,mul_add,map_add,left,zero_add] at eq

theorem pair_one (z : PosA G 1 S) (w : PosB G 1 T) (hb : 1 ≤ b) (ha : 1 ≤ a) :
    M G (wz * (z.shift hb).r 0 * (w.shift ha).r 0) = 0 := by
  have low : M G (wz * S.r 1 * T.e 0) = 0 := by
    apply Transfer.span_test (w.kind 0)
    intro x y s t h
    unfold kindB at h
    by_cases h' : y < b
    · exact z.basic 1 (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show t=b-1 by omega,←z.back hb (by omega : 0 < 1) x y s (by omega)]
    exact z.edge hb le_rfl x y s (by omega) (by omega) (by omega)
  have top := w.test (1-0) (z.N 0)
    (span_mono (by unfold box;intros;omega) (z.bounds 0)) (z.diag 0)
  have eq := z.tail 1 le_rfl
  rw [Nat.sub_self,z.start] at eq
  rw [w.tail 0 (by omega),eq] at top
  have h : M G (wz * S.r 1 * T.r 0) = 0 := by
    rw [←top];congr 1;change xi * eta * _ * _ = _;ring
  rw [T.recurs 0,mul_add,map_add,low,zero_add] at h
  rw [z.shift_zero,w.shift_zero,←h];congr 1;unfold v;ring

theorem PosA.pair_main (z : PosA G j S) (w : PosB G k T) (hm : 1 ≤ b) (hc : 1 ≤ a)
    (hj : 1 ≤ j) (hk : 1 ≤ k) (hg : g ≤ i-1) (hh : h ≤ i) (room : 2 ≤ j ∨ j ≤ i) :
    M G (wz * mono h g 0 0 * (z.shift hm).r i * (w.shift hc).r 0) = 0 := by
  by_cases hi : j < i
  · simp [z.above hm hi]
  let L : Poly a b := mono h g 0 0
  have extra : M G (wz * L * z.p hm i * (w.shift hc).r 0) = 0 := by
    have u := w.van hc hk 0 (L * z.p hm i)
      (mono_span _ _ _ _ (z.parts hm i).1 (by unfold testA firstA;intros;omega))
    rw [←u];congr 1;ring
  change M G (wz * L * (X 2 * S.r (i+1) + z.p hm i) * _) = 0
  rw [mul_add,add_mul,map_add,extra,add_zero,w.shift_zero]
  by_cases ij : j=i
  · simp [z.high (i+1) (by omega)]
  have left (p q) : M G (z.U p * (L * w.N q)) = 0 := by
    apply z.test
    · exact mono_span _ _ _ _ (w.bounds q) (by unfold box;intros;omega)
    intro x y r;rw [at_mul,w.diag q,mul_zero]
  have right (p) (hp : p ≤ j-(i+1)) (q) : M G (w.U q * (L * z.N p)) = 0 := by
    apply w.test
    · exact mono_span _ _ _ _ (z.bounds p) (by unfold box;intros;omega)
    intro x y r;rw [at_mul,z.diag p,mul_zero]
  have eq := v_rotate L z.N z.U w.N w.U (j-(i+1)) (k-1) z.start z.step w.step left right
  rw [z.tail (i+1) (by omega),w.tail 1 hk] at eq
  rw [←eq];congr 1;unfold v;change xi * eta * _ * _ * _ = _;ring


theorem PosB.pair_main (z : PosB G j S) (w : PosA G k T) (hm : 1 ≤ a) (hc : 1 ≤ b)
    (hj : 1 ≤ j) (hk : 1 ≤ k) (hg : g ≤ i-1) (hh : h ≤ i) (room : 2 ≤ j ∨ j ≤ i) :
    M G (wz * mono g h 0 0 * (z.shift hm).r i * (w.shift hc).r 0) = 0 := by
  by_cases hi : j < i
  · simp [z.above hm hi]
  let L : Poly a b := mono g h 0 0
  have extra : M G (wz * L * z.p hm i * (w.shift hc).r 0) = 0 := by
    have u := w.van hc hk 0 (L * z.p hm i)
      (mono_span _ _ _ _ (z.parts hm i).1 (by unfold testB firstB;intros;omega))
    rw [←u];congr 1;ring
  change M G (wz * L * (X 3 * S.r (i+1) + z.p hm i) * _) = 0
  rw [mul_add,add_mul,map_add,extra,add_zero,w.shift_zero]
  by_cases ij : j=i
  · simp [z.high (i+1) (by omega)]
  have left (p q) : M G (z.U p * (L * w.N q)) = 0 := by
    apply z.test
    · exact mono_span _ _ _ _ (w.bounds q) (by unfold box;intros;omega)
    intro x y r;rw [at_mul,w.diag q,mul_zero]
  have right (p) (hp : p ≤ j-(i+1)) (q) : M G (w.U q * (L * z.N p)) = 0 := by
    apply w.test
    · exact mono_span _ _ _ _ (z.bounds p) (by unfold box;intros;omega)
    intro x y r;rw [at_mul,z.diag p,mul_zero]
  have eq := v_rotate L z.N z.U w.N w.U (j-(i+1)) (k-1) z.start z.step w.step left right
  rw [z.tail (i+1) (by omega),w.tail 1 hk] at eq
  rw [←eq];congr 1;unfold v;change xi * eta * _ * _ * _ = _;ring

theorem PosA.pair (z : PosA G j S) (w : PosB G k T) (hm : 1 ≤ b) (hc : 1 ≤ a)
    (hj : 1 ≤ j) (hk : 1 ≤ k) (hg : g ≤ i-1) (hh : h ≤ i) :
    M G (wz * mono h g 0 0 * (z.shift hm).r i * (w.shift hc).r 0) = 0 := by
  by_cases room : 2 ≤ j ∨ j ≤ i
  · exact z.pair_main w hm hc hj hk hg hh room
  obtain rfl : j=1 := by omega
  obtain rfl : i=0 := by omega
  obtain rfl : h=0 := by omega
  obtain rfl : g=0 := by omega
  by_cases k2 : 2 ≤ k
  · have eq := w.pair_main z hc hm hk hj (i:=0) (g:=0) (h:=0) (by omega) le_rfl (.inl k2)
    rw [←eq];congr 1;ring
  obtain rfl : k=1 := by omega
  rw [show (mono 0 0 0 0 : Poly a b)=1 by simp [mono],mul_one]
  exact pair_one z w hm hc

#print axioms PosA.pair


theorem PosB.pair (z : PosB G j S) (w : PosA G k T) (hm : 1 ≤ a) (hc : 1 ≤ b)
    (hj : 1 ≤ j) (hk : 1 ≤ k) (hg : g ≤ i-1) (hh : h ≤ i) :
    M G (wz * mono g h 0 0 * (z.shift hm).r i * (w.shift hc).r 0) = 0 := by
  by_cases room : 2 ≤ j ∨ j ≤ i
  · exact z.pair_main w hm hc hj hk hg hh room
  obtain rfl : j=1 := by omega
  obtain rfl : i=0 := by omega
  obtain rfl : h=0 := by omega
  obtain rfl : g=0 := by omega
  by_cases k2 : 2 ≤ k
  · have eq := w.pair_main z hc hm hk hj (i:=0) (g:=0) (h:=0) (by omega) le_rfl (.inl k2)
    rw [←eq];congr 1;ring
  obtain rfl : k=1 := by omega
  rw [show (mono 0 0 0 0 : Poly a b)=1 by simp [mono],mul_one]
  rw [← pair_one w z hc hm];congr 1;ring

#print axioms PosB.pair

end
end Harborth.TwoOdd47
