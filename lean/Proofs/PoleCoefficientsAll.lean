import PoleCoefficientsExpansion

/-! Arbitrary order: strip descent and transport, nodes_v2 §6.2–3 (9)–(11).
The strip bounds (7) are hypotheses on the translated member. -/
namespace Harborth.PoleCoefficients
open Harborth.EvenStage Harborth.Paper1 Finset Harborth.EvenScalar.Grid.Odd
open Harborth.EvenScalar (Grid Mask Tri)
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d L : ℕ}
    (G : Grid K (2*a+1) (2*d)) (D : Data K (2*a+1) (2*d))
    (R : Mask K (2*a+1) (2*d)) (C : Fin (2*d) → EdgeVec K (2*a+1) (2*d))
    {B A : Pairing K (2*a+1) (2*d)} {W : Func K} {P : ℕ → Tri K}

def Vanish (c : ℕ) (U : Tri K) :=
  ∀ k q l : ℕ, k+2 ≤ a → q < d+c → l ≤ a+c → bracket G R U k q l = 0

def Tiers (L : ℕ) (W : Func K) :=
  ∀ c ≤ L, ∀ p q k l : ℕ, p+c < d → q < d+c → k+c ≤ a → l ≤ a+c →
    raw D p q k l (fun u s v y => (u-v)*W u s v y) = 0

omit [CharP K 2] in
lemma tiers_eval {J : Coeff K a d L} (h : D.Keys 1 J) : Tiers D L (eval J) := by
  intro c hc p q k l hp hq hk hl
  rw [raw_key]; exact h c hc p q k l hp hq (by omega) (by omega)

theorem strip_descent (hs : D.x = G.s) (hu : D.u = G.u)
    (hp : Path A) (hA : D.lift = lift B A)
    (hl : ∀ p i q j, D.lift p i q j = R p q j + C i q j)
    (ind : Independent G) (bin : Binary R) (dec : Decomposition a d L W P)
    (hd : 2 ≤ d) (hL : L < d) (keys : Tiers D L W) :
    ∀ c ≤ L, Vanish G R c (P c) := by
  intro c hc
  suffices step : ∀ c ≤ L, (∀ t, c < t → t ≤ L → Vanish G R t (P t)) → Vanish G R c (P c) by
    generalize he : L-c = n
    induction n using Nat.strong_induction_on generalizing c with
    | h n ih =>
      exact step c hc (fun t ht htl => ih (L-t) (by omega) t htl rfl)
  clear hc c
  intro c hc ih
  have reduce (p k q l : ℕ) (hpc : p+c ≤ d) (hk : k+2 ≤ a)
      (hq : q ≤ d+c) (hy : l ≤ a+c) :
      raw D p q k l W = (if p+c = d then 1 else 0) * bracket G R (P c) k q l := by
    rw [expansion G D R C hs hu hp hA hl dec hd (p:=p) (by omega) hk q l,sum_eq_single_of_mem c (mem_range.mpr (by omega))]
    · unfold power
      rw [power_sum G.hu _ (by omega)]
      split_ifs <;> first | rfl | omega
    intro t ht htc
    have ht' := mem_range.mp ht
    rcases lt_or_gt_of_ne htc with h|h
    · unfold power
      rw [power_sum G.hu _ (by omega),if_neg (by omega),zero_mul]
    rw [ih t h (by omega) k q l hk (by omega) (by omega),mul_zero]
  have first (k q l : ℕ) (hk : k+2 ≤ a) (hkc : k+c ≤ a) (hq : q < d+c) (hy : l ≤ a+c) :
      bracket G R (P c) k q l = 0 := by
    have eq := shift D W (d-c-1) q k l
    rw [keys c hc _ _ _ _ (by omega) hq hkc hy,
      reduce _ _ _ _ (by omega) hk (by omega) hy,if_pos (by omega),one_mul,
      reduce _ _ _ _ (by omega) hk (by omega) hy,if_neg (by omega),zero_mul,sub_zero] at eq
    exact eq
  intro k q l hk hq hy
  by_cases small : c ≤ 2
  · exact first k q l hk (by omega) hq hy
  exact extend G R ind bin (by omega) (dec.1 c hc)
    (fun k q l hkc => first k q l (by omega) hkc) hk hq hy

theorem all_orders (hs : D.x = G.s) (hu : D.u = G.u)
    (hp : Path A) (hA : D.lift = lift B A)
    (hl : ∀ p i q j, D.lift p i q j = R p q j + C i q j)
    (ind : Independent G) (bin : Binary R) (dec : Decomposition a d L W P)
    (hd : 2 ≤ d) (hL : L < d) (keys : Tiers D L W)
    (Q : ℕ → Func K) {j : ℕ} (start : Q 0 = W)
    (div : ∀ i < j, Q i = fun u s v y => (u-v)*Q (i+1) u s v y)
    (box : ∀ i < j, Q (i+1) ∈ Box a (2*d-2)) :
    Tests D (Q j) a := by
  apply transport D hp hA (by omega) Q _ div box
  rw [start]
  intro p q k l hpd hq hk hy
  rw [expansion G D R C hs hu hp hA hl dec hd hpd hk]
  apply sum_eq_zero
  intro c hc
  by_cases h : p+c < d
  · unfold power
    rw [power_sum G.hu _ (by omega),if_neg (by omega),zero_mul]
  rw [strip_descent G D R C hs hu hp hA hl ind bin dec hd hL keys c
    (Nat.le_of_lt_succ (mem_range.mp hc)) k q l hk (by omega) (by omega),mul_zero]

#print axioms all_orders
end
end Harborth.PoleCoefficients
