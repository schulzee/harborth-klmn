import SixColumnGrid
/-! Stages 2–4 of Theorem A2, from the restricted master identity, the
interior detector and path splitting. -/
namespace Harborth.SixColumn
noncomputable section
variable {K : Type} [Field K] {a n : ℕ}

abbrev Responses (n : ℕ) (K : Type) := Grid n K → ℕ → ℕ → Fin 6 → K

structure Laws (a : ℕ) (W : Nodes K n) (C : Grid n K)
    (H : Grid n K → Tests K) (D : Responses n K) : Prop where
  cyclic : ∀ J m, Cols W J (5+m) → ∀ p q k l, p ≤ m → H J p q k l = 0
  linear : ∀ J p q k l, H (raise W J) p q k l =
    H J (p+1) q k l + H J p (q+1) k l
  detector : ∀ J, Rows W J a → Sym J → (∀ r i, J r r i i = 0) →
    (∀ k l, k < a → l < a → ∀ i, D J k l i = 0) → Diag J
  split : ∀ J, Cols W J 6 → Rows W J (a+1) → Sym J → Cross C J →
    ∀ p q k l, p ≤ 3 → q ≤ 2 → k < a → l < a →
      moment W.u W.b (D (shift W J) k l) (p+q) =
        step (H J) p q k l + step (H J) q p l k

variable {W : Nodes K n} {C J : Grid n K} {H : Grid n K → Tests K} {D : Responses n K}

def ZeroTests (a : ℕ) (F : Tests K) : Prop :=
  ∀ p q k l, p ≤ 3 → p+q ≤ 5 → k < a → l < a → F p q k l = 0

lemma Laws.step_raise (L : Laws a W C H D) (J : Grid n K) (p q k l : ℕ) :
    step (H (raise W J)) p q k l =
    step (H J) (p+1) q k l + step (H J) p (q+1) k l := by
  simp only [step,L.linear]
  ring

lemma Laws.step_cyclic (L : Laws a W C H D) {m : ℕ} (h : Cols W J (5+m))
    (p q k l : ℕ) (hp : p ≤ m) : step (H J) p q k l = 0 := by
  simp only [step,L.cyclic J m h p q _ _ hp,add_zero]

variable [CharP K 2]

/-- At the first quotient the two-step recurrence cancels the middle
term. The endpoint (2,3) uses tier 1, the endpoint (3,2) tier 0. -/
lemma Laws.first_quotient (L : Laws a W C H D) (h : Cols W J 6)
    (keys : ∀ p q k l, p ≤ 1 → p+q ≤ 3 → k < a → l < a →
      step (H (raise W J)) (p+1) q k l + step (H (raise W J)) p (q+1) k l = 0) :
    ZeroTests a (step (H J)) := by
  intro p q k l hp hq hk hl
  by_cases small : p ≤ 1
  · exact L.step_cyclic (m := 1) h p q k l small
  have z := keys (p-2) q k l (by omega) (by omega) hk hl
  rw [L.step_raise,L.step_raise,show p-2+1+1 = p by omega,
    L.step_cyclic (m := 1) h (p-2) _ _ _ (by omega),add_zero,add_assoc,
    CharTwo.add_self_eq_zero,add_zero] at z
  exact z

lemma Laws.diagonal (L : Laws a W C H D) (ha : 0 < a)
    (h : Cols W J 6) (r : Rows W J (a+1)) (s : Sym J) (c : Cross C J)
    (z : ZeroTests a (step (H J))) : Diag J := by
  apply unshift (a := a+1) (by omega) r
  apply L.detector _ r.shift'
  · intro i j x y; simp only [shift,s i j x y,add_comm (W.s i)]
  · intro i j; simp [shift,CharTwo.add_self_eq_zero]
  intro k l hk hl
  apply separate W.hu W.hb
  intro p q hp hq _ _
  rw [L.split J h r s c p q k l hp hq hk hl,
    z p q k l hp (by omega) hk hl,z q p l k (by omega) (by omega) hl hk,add_zero]

lemma Laws.finish (L : Laws a W C H D) (ha : 0 < a) (m : ℕ) {J : Grid n K}
    (h : Cols W J (6+m)) (r : Rows W J (a+1)) (s : Sym J) (c : Cross C J)
    (z : ZeroTests a (step (H J))) : J = 0 := by
  by_cases big : 4 ≤ m
  · funext i j
    exact (h i j).zero W.hu W.hb (by omega)
  have h6 : Cols W J 6 := fun i j p q hp => h i j p q (by omega)
  have d := L.diagonal ha h6 r s c z
  have h' : Cols W (next W J) (6+(m+1)) := by
    rw [← Nat.add_assoc]
    exact h.next' d
  have z' : ZeroTests a (step (H (next W J))) := by
    apply tier_cancel
    · intro p q k l hp hq hk hl
      rw [← L.step_raise,raise_next d]
      exact z _ _ _ _ (by omega) (by omega) hk hl
    intro q k l _ _ _
    exact L.step_cyclic (m := 0) (fun i j p q hp => h' i j p q (by omega)) _ _ _ _ le_rfl
  have e := L.finish ha (m+1) h' r.next' (s.next' h (by omega) d) (c.next' W) z'
  rw [← raise_next d W,e]
  funext i j p q
  simp [raise]
termination_by 4-m

theorem base (L : Laws a W C H D) (ha : 0 < a) (h : Cols W J 5)
    (r : Rows W J a) (s : Sym J) (c : Cross C J) (alt : ∀ i j, J i i j j = 0)
    (top : ∀ t i j, M W.s W.c (fun r => J r t i j) a =
        M W.s W.c (fun r => J r t i i) a)
    (master : ∀ p q k l, p ≤ 3 → q ≤ 2 → k < a → l < a →
      moment W.u W.b (D J k l) (p+q) = H J p q k l + H J p q l k)
    (tiers : Tiers (a-1) (step (H J)))
    (keys : Diag J → ∀ p q k l, p ≤ 1 → p+q ≤ 3 → k < a → l < a →
      step (H J) (p+1) q k l + step (H J) p (q+1) k l = 0) : J = 0 := by
  have d := L.detector _ r s alt (first_detector_tests W.hu W.hb tiers
    (fun q k l _ _ _ => L.cyclic J 0 h _ _ _ _ le_rfl) master)
  have z := L.first_quotient (h.next' d) (by rw [raise_next d]; exact keys d)
  have e := L.finish ha 0 (h.next' d) (r.improve d top).next' (s.next' h (by decide) d)
    (c.next' W) z
  rw [← raise_next d W,e]
  funext i j p q
  simp [raise]

#print axioms base
end
end Harborth.SixColumn
