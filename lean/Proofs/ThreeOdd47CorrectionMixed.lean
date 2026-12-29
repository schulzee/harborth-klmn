import ThreeOdd47CorrectionTests
namespace Harborth.ThreeOdd47.Slot.Lim
open Finset
noncomputable section
variable {a b i j k g h : ℕ} {G : B1 a b 1} {S T : Tail a b}
set_option maxHeartbeats 1200000

theorem rotate (L : Poly a b) (N U D V : ℕ → Poly a b) (m : ℕ)
    (start : U 0 = N 0) (step : ∀ m, U (m+1) = N (m+1) + v * U m)
    (step' : ∀ n, V (n+1) = D (n+1) + v * V n)
    (left : ∀ i n, M G (U i * (L * D n)) = 0)
    (right : ∀ i ≤ m, ∀ n, M G (V n * (L * N i)) = 0) :
    ∀ n, M G (U m * (L * V n)) = 0 := by
  induction m with
  | zero =>
    intro n
    rw [start,← right 0 le_rfl n];congr 1;ring
  | succ m ih =>
    intro n
    have f := ih (fun i hi => right i (by omega)) (n+1)
    rw [step',mul_add,mul_add,map_add,left,zero_add] at f
    rw [step,add_mul,map_add]
    rw [show M G (v * U m * (L * V n)) = 0 by rw [← f];congr 1;ring,add_zero]
    rw [← right (m+1) le_rfl n];congr 1;ring

theorem PosA.wide (z : PosA G j T)
    (E : Poly a b) (he : E ∈ span a b (fun x y s t => x < a+j ∧ y < b+j ∧ s ≤ a ∧ t < b)) :
    M G (wz * T.r 0 * E) = 0 := by
  have mem : eta * E ∈ span a b (boxA a b j) := by
    rw [show (eta : Poly a b) = mono 0 1 0 0 + mono 0 0 0 1 by simp [eta,mono],add_mul]
    exact Submodule.add_mem _ (mono_span _ _ _ _ he (by unfold boxA;intros;omega))
      (mono_span _ _ _ _ he (by unfold boxA;intros;omega))
  have v := z.test (j-0) _ mem (by intro p q r; simp [atPair,eta,CharTwo.add_self_eq_zero])
  rw [z.tail 0 (by omega)] at v
  rw [← v];congr 1;change (xi * eta) * _ * _ = _;ring

theorem PosB.wide (z : PosB G j T)
    (E : Poly a b) (he : E ∈ span a b (fun x y s t => x < a+j ∧ y < b+j ∧ s < a ∧ t ≤ b)) :
    M G (wz * T.r 0 * E) = 0 := by
  have mem : xi * E ∈ span a b (boxB a b j) := by
    rw [show (xi : Poly a b) = mono 1 0 0 0 + mono 0 0 1 0 by simp [xi,mono],add_mul]
    exact Submodule.add_mem _ (mono_span _ _ _ _ he (by unfold boxB;intros;omega))
      (mono_span _ _ _ _ he (by unfold boxB;intros;omega))
  have v := z.test (j-0) _ mem (by intro p q r; simp [atPair,xi,CharTwo.add_self_eq_zero])
  rw [z.tail 0 (by omega)] at v
  rw [← v];congr 1;change (xi * eta) * _ * _ = _;ring

theorem PosA.mixed (z : PosA G j S) (w : PosB G k T)
    (hj : 1 ≤ j) (hk : 1 ≤ k) (hg : g ≤ i-1) (hh : h ≤ i) :
    M G (wz * mono g h 0 0 * S.r i * T.r 0) = 0 := by
  let L : Poly a b := mono g h 0 0
  by_cases hi : j < i
  · rw [z.high _ hi];simp
  by_cases ep : i = j
  · subst i
    have u := w.wide (L * S.e j) (mono_span _ _ _ _ (z.kind j) (by unfold kindA;intros;omega))
    rw [z.top,← u];congr 1;unfold L;ring
  have left (m n) : M G (z.U m * (L * w.N n)) = 0 := by
    apply z.test
    · exact mono_span _ _ _ _ (w.bounds n) (by unfold boxA;intros;omega)
    intro p q r
    rw [at_mul,w.diag n, mul_zero]
  have right (m) (hm : m ≤ j-i) (n) : M G (w.U n * (L * z.N m)) = 0 := by
    apply w.test
    · exact mono_span _ _ _ _ (z.bounds m) (by unfold boxB;intros;omega)
    intro p q r
    rw [at_mul,z.diag m,mul_zero]
  have eq := rotate L z.N z.U w.N w.U (j-i) z.start z.step w.step left right (k-0)
  rw [z.tail _ (by omega),w.tail 0 (by omega)] at eq
  rw [← eq];congr 1;unfold L;change xi * eta * _ * _ * _ = _;ring

#print axioms PosA.mixed


theorem PosB.mixed (z : PosB G j S) (w : PosA G k T)
    (hj : 1 ≤ j) (hk : 1 ≤ k) (hg : g ≤ i-1) (hh : h ≤ i) :
    M G (wz * mono h g 0 0 * S.r i * T.r 0) = 0 := by
  let L : Poly a b := mono h g 0 0
  by_cases hi : j < i
  · rw [z.high _ hi];simp
  by_cases ep : i = j
  · subst i
    have u := w.wide (L * S.e j) (mono_span _ _ _ _ (z.kind j) (by unfold kindB;intros;omega))
    rw [z.top,← u];congr 1;unfold L;ring
  have left (m n) : M G (z.U m * (L * w.N n)) = 0 := by
    apply z.test
    · exact mono_span _ _ _ _ (w.bounds n) (by unfold boxB;intros;omega)
    intro p q r
    rw [at_mul,w.diag n, mul_zero]
  have right (m) (hm : m ≤ j-i) (n) : M G (w.U n * (L * z.N m)) = 0 := by
    apply w.test
    · exact mono_span _ _ _ _ (z.bounds m) (by unfold boxA;intros;omega)
    intro p q r
    rw [at_mul,z.diag m,mul_zero]
  have eq := rotate L z.N z.U w.N w.U (j-i) z.start z.step w.step left right (k-0)
  rw [z.tail _ (by omega),w.tail 0 (by omega)] at eq
  rw [← eq];congr 1;unfold L;change xi * eta * _ * _ * _ = _;ring

#print axioms PosB.mixed

end
end Harborth.ThreeOdd47.Slot.Lim
