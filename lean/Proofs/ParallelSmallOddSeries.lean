import ParallelSmallOddDetector

/-! Vector-valued interpolation and the exceptional high-power terms. -/
namespace Harborth.ParallelSmallOdd
open Harborth.Paper1 Finset Polynomial
noncomputable section
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {n h m : ℕ}

def series (c : Fin n → V) (z : K) := ∑ k, z ^ k.val • c k

lemma series_inj {x : Fin n → K} (hx : Function.Injective x)
    (mle : m ≤ n) {c : Fin m → V} (z : ∀ i, series c (x i) = 0) : ∀ k, c k = 0 := by
  intro k
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro f
  have a : (fun j => f (c j)) = 0 := by
    apply uni_inj (hw := hx.comp (Fin.castLE_injective mle))
    intro i
    have v := congrArg f (z (Fin.castLE mle i))
    simpa only [series,map_sum,map_smul,smul_eq_mul,map_zero,Function.comp_apply,mul_comm] using v
  exact congrFun a k

lemma weight_power {x : Fin (2*h+1) → K} (hx : Function.Injective x)
    (s k : ℕ) (e : s+k ≤ 2*h) :
    (∑ i, wt x s i * x i ^ k) = if s+k = 2*h then 1 else 0 := by
  have t := coeff_top_eq_sum_lagrange hx (by omega) (P := X^(s+k))
    (by rw [natDegree_X_pow]; omega)
  simpa only [wt,mul_assoc,← pow_add,eval_pow,eval_X,coeff_X_pow,Nat.add_sub_cancel,
    eq_comm (a:=2*h)] using t.symm

lemma moment_series {x : Fin (2*h+1) → K} (hx : Function.Injective x)
    (c : Fin m → V) {s : ℕ} (e : s+m ≤ 2*h) :
    ∑ i, wt x s i • series c (x i) = 0 := by
  simp only [series,smul_sum,smul_smul]
  rw [sum_comm]
  refine sum_eq_zero fun k _ => ?_
  rw [← sum_smul,weight_power hx _ _ (by omega),if_neg (by omega),zero_smul]

def core (A : Fin (h+1) → Fin (h+1) → V) (u v : K) :=
  series (fun k => series (A k) v) u

lemma core_flip (A : Fin (h+1) → Fin (h+1) → V) (u v : K) :
    core A u v = core (fun i j => A j i) v u := by
  simp only [core,series,smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _

lemma core_inj {x : Fin (2*h+1) → K} (hx : Function.Injective x)
    {A : Fin (h+1) → Fin (h+1) → V}
    (z : ∀ i j, core A (x i) (x j) = 0) : ∀ k l, A k l = 0 := by
  intro k
  exact series_inj hx (by omega) (fun j =>
    series_inj hx (m:=h+1) (c:=fun r => series (A r) (x j)) (by omega) (fun i => z i j) k)

def first (A : Fin (h+1) → Fin (h+1) → V) (G H : Fin h → V) (u v : K) :=
  core A u v + v^(h+1) • series G u + u^(h+1) • series H v

lemma first_flip (A : Fin (h+1) → Fin (h+1) → V) (G H : Fin h → V) (u v : K) :
    first A G H u v = first (fun k l => A l k) H G v u := by
  unfold first
  rw [core_flip A,add_right_comm]

lemma first_moment {x : Fin (2*h+1) → K} (hx : Function.Injective x)
    (A : Fin (h+1) → Fin (h+1) → V) (G H : Fin h → V) (u : K)
    {s : ℕ} (hs : s < h) :
    (∑ j, wt x s j • first A G H u (x j)) =
      if s+1 = h then series G u else 0 := by
  simp only [first,smul_add,sum_add_distrib]
  have a : (∑ j, wt x s j • core A u (x j)) = 0 := by
    simp_rw [core_flip A]
    exact moment_series hx (fun i => series (fun k => A k i) u) (by omega)
  have b : (∑ j, wt x s j • u^(h+1) • series H (x j)) = 0 := by
    simp_rw [smul_comm _ (u^(h+1))]
    rw [← smul_sum,moment_series hx _ (by omega),smul_zero]
  rw [a,b,zero_add,add_zero]
  simp_rw [smul_smul]
  rw [← sum_smul,weight_power hx _ _ (by omega)]
  split_ifs <;> first | omega | simp

lemma first_total {x : Fin (2*h+1) → K} (hx : Function.Injective x)
    (A : Fin (h+1) → Fin (h+1) → V) (G H : Fin h → V)
    {r s : ℕ} (e : r+s < 2*h) :
    moment x (fun i j => first A G H (x i) (x j)) r s = 0 := by
  have aux (B : Fin (h+1) → Fin (h+1) → V) (U W : Fin h → V)
      (a b : ℕ) (hb : b < h) (p : a+b < 2*h) :
      moment x (fun i j => first B U W (x i) (x j)) a b = 0 := by
    simp only [moment,first_moment hx B U W _ hb]
    by_cases q : b+1 = h
    · simp only [if_pos q]; exact moment_series hx _ (by omega)
    · simp [q]
  by_cases p : s < h
  · exact aux _ _ _ _ _ p e
  rw [moment_flip]
  simp_rw [first_flip A]
  exact aux _ _ _ _ _ (by omega) (by omega)

#print axioms first_total
end
end Harborth.ParallelSmallOdd
