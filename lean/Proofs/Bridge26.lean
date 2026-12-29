import AllEvenThreeAxisReduction
import Mathlib.Tactic
import Mathlib.Analysis.Real.Sqrt

/-! Public K26n/K24n bridges, §3. Universal weighted parity-cut identity.
We use two labelled copies of each half-block, thus |A|=2a and |B|=2b.
Order matrices may be arbitrary Boolean matrices. On a cyclic order the pair
bit compares positions in a fixed linear representative. A change of the
starting point introduces a cut and does not change the minimum.
-/
namespace Harborth.Bridge26
open Finset
noncomputable section

abbrev V (a b : ℕ) := (Fin a ⊕ Fin b) × Bool
abbrev Bits (α : Type) := α → α → Bool

variable {α : Type} [Fintype α] [DecidableEq α]

def wt (a b : ℕ) (t : ℝ) (i : V a b) : ℝ :=
  Sum.elim (fun _ => 1) (fun _ => t) i.1

def sg (x : Bool) : ℝ := if x then 1 else -1

/-- A cut is recorded by side labels, with global complement redundant. -/
def cut (s : α → Bool) (i j : α) : Bool := s i ^^ s j

/-- XOR of the two order bits, 1, and the cut, off the diagonal. -/
def bit (p q : Bits α) (s : α → Bool) (i j : α) : Bool :=
  !(p i j ^^ q i j ^^ cut s i j)

def cost (w : α → ℝ) (z : Bits α) : ℝ :=
  ∑ i, ∑ j, if i ≠ j ∧ z i j = true then w i * w j else 0

def imb (w : α → ℝ) (s : α → Bool) := ∑ i, w i * sg (s i)

theorem cost_diagonal (w : α → ℝ) (p : Bits α) (s : α → Bool) :
    2 * cost w (bit p p s) =
      (∑ i, w i)^2 + (imb w s)^2 - 2 * ∑ i, w i ^ 2 := by
  have point (i j : α) :
      2 * (if i ≠ j ∧ bit p p s i j = true then w i * w j else 0) =
        w i * w j + w i * sg (s i) * (w j * sg (s j)) -
        (if i = j then 2 * w i ^ 2 else 0) := by
    by_cases h : i = j
    · subst j
      cases e : s i <;> simp [sg] <;> ring
    · cases e : s i <;> cases f : s j <;> cases g : p i j <;>
        simp [bit,cut,sg,h,e,f,g] <;> ring
  unfold cost imb
  simp_rw [Finset.mul_sum, point, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp [pow_two, Finset.sum_mul, Finset.mul_sum]
  exact congrArg₂ (· + ·) Finset.sum_comm Finset.sum_comm

variable {a b : ℕ}

def target (a b : ℕ) (t : ℝ) := t * b * (b - 1 : ℝ) + 2 * a * b + a * (a - 1 : ℝ) / t

/-- Ordered pairs are counted twice; weights are 1 and t, so divide by 2t. -/
def val (t : ℝ) (p q : Bits (V a b)) (s : V a b → Bool) :=
  cost (wt a b t) (bit p q s) / (2*t)

theorem perfect_square (t : ℝ) (ht : 0 < t) (p : Bits (V a b)) (s : V a b → Bool) :
    val t p p s = target a b t + (imb (wt a b t) s)^2 / (4*t) := by
  have weight : ∑ i, wt a b t i = 2 * a + 2 * b * t := by
    simp [Fintype.sum_prod_type, Fintype.sum_sum_type, wt]
    ring
  have squares : ∑ i, (wt a b t i)^2 = 2 * a + 2 * b * t^2 := by
    simp [Fintype.sum_prod_type, Fintype.sum_sum_type, wt]
    ring
  have h := cost_diagonal (wt a b t) p s
  rw [weight,squares] at h
  unfold val target
  field_simp
  nlinarith

def dist (t : ℝ) (p q : Bits (V a b)) :=
  Finset.univ.inf' Finset.univ_nonempty (val t p q)

theorem dist_le (t : ℝ) (p q : Bits (V a b)) (s : V a b → Bool) :
    dist t p q ≤ val t p q s := Finset.inf'_le _ (Finset.mem_univ s)

theorem diag (t : ℝ) (ht : 0 < t) (p : Bits (V a b)) : dist t p p = target a b t := by
  apply le_antisymm
  · apply le_trans (dist_le t p p Prod.snd)
    have h : imb (wt a b t) Prod.snd = 0 := by
      simp [imb, Fintype.sum_prod_type, wt, sg]
    rw [perfect_square t ht, h]
    simp
  · apply Finset.le_inf'
    intro s _
    rw [perfect_square t ht]
    exact le_add_of_nonneg_right (by positivity)


/-- If two input order matrices differ by reversal and an arbitrary cut,
pairing either one with a third order gives the diagonal lower bound. -/
def Reversed (p r : Bits α) := ∃ h : α → Bool, ∀ i j, i ≠ j →
  r i j = !(p i j ^^ cut h i j)

theorem cost_reverse (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)
    (p r q : Bits α) (h : Reversed p r) (s u : α → Bool) :
    ∃ v, cost w (bit p p v) ≤ cost w (bit p q s) + cost w (bit r q u) := by
  obtain ⟨d,hd⟩ := h
  let v := fun i => d i ^^ s i ^^ u i
  refine ⟨v, ?_⟩
  unfold cost
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  by_cases hij : i = j
  · subst j; simp
  have eq : bit p p v i j = (bit p q s i j ^^ bit r q u i j) := by
    unfold bit
    rw [hd i j hij]
    unfold cut v
    generalize p i j = p₀, q i j = q₀, d i = d₁, d j = d₂, s i = s₁, s j = s₂, u i = u₁, u j = u₂
    revert p₀ q₀ d₁ d₂ s₁ s₂ u₁ u₂
    decide
  rw [eq]
  have nn := mul_nonneg (hw i) (hw j)
  cases e : bit p q s i j <;> cases f : bit r q u i j <;> simp [hij,nn]

theorem reverse_triangle (t : ℝ) (ht : 0 < t) (p r q : Bits (V a b))
    (h : Reversed p r) : dist t p p ≤ dist t p q + dist t r q := by
  obtain ⟨s,_,hs⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (val t p q)
  obtain ⟨u,_,hu⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (val t r q)
  have hw (i : V a b) : 0 ≤ wt a b t i := by
    unfold wt; cases i.1 <;> simp [ht.le]
  obtain ⟨v,hv⟩ := cost_reverse _ hw p r q h s u
  refine le_trans (dist_le t p p v) ?_
  change val t p p v ≤ Finset.univ.inf' _ (val t p q) + Finset.univ.inf' _ (val t r q)
  rw [hs,hu]
  unfold val
  rw [← add_div]
  exact div_le_div_of_nonneg_right hv (by positivity)

/-! Pass to the exact anchored convention of the paper. -/

def nz (k i j : α) := decide (i ≠ k ∧ j ≠ k)
def toggle (k : α) (s : α → Bool) := fun i => s i ^^ decide (i = k)
def anchoredBit (k : α) (p q : Bits α) (s : α → Bool) (i j : α) :=
  p i j ^^ q i j ^^ nz k i j ^^ cut s i j

theorem anchoredEq (k : α) (w : α → ℝ) (p q : Bits α) (s : α → Bool) :
    cost w (anchoredBit k p q s) = cost w (bit p q (toggle k s)) := by
  unfold cost
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : i = j
  · subst j; simp
  have eq : anchoredBit k p q s i j = bit p q (toggle k s) i j := by
    simp only [anchoredBit, bit, nz, toggle, cut]
    generalize p i j = x, q i j = y, s i = a₁, s j = a₂
    by_cases hi : i = k
    · have hj : j ≠ k := by grind
      simp [hi,hj]
    by_cases hj : j = k
    · simp [hi,hj]
    simp [hi,hj]
  rw [eq]

def anchoredVal (k : V a b) (t : ℝ) (p q : Bits (V a b)) (s : V a b → Bool) :=
  cost (wt a b t) (anchoredBit k p q s) / (2*t)

/-- Minimum over the 2^(m-1) cuts fixing k. -/
def D (k : V a b) (t : ℝ) (p q : Bits (V a b)) :=
  (Finset.univ.filter fun s : V a b → Bool => s k = false).inf'
    ⟨fun _ => false, by simp⟩ (anchoredVal k t p q)

theorem D_eq (k : V a b) (t : ℝ) (p q : Bits (V a b)) : D k t p q = dist t p q := by
  apply le_antisymm
  · apply Finset.le_inf'
    intro v _
    let s := fun i => toggle k v i ^^ toggle k v k
    have hs : s ∈ Finset.univ.filter (fun s : V a b → Bool => s k = false) := by simp [s]
    refine le_trans (Finset.inf'_le (anchoredVal k t p q) hs) ?_
    unfold anchoredVal val
    rw [anchoredEq]
    have eq : bit p q (toggle k s) = bit p q v := by
      funext i j
      simp only [bit, cut, s, toggle]
      generalize p i j = x, q i j = y, v i = u, v j = w, v k = z,
        decide (i = k) = f, decide (j = k) = g, decide (k = k) = h
      revert x y u w z f g h
      decide
    rw [eq]
  · apply Finset.le_inf'
    intro s _
    unfold anchoredVal
    rw [anchoredEq]
    exact dist_le t p q (toggle k s)

omit [Fintype α] in
theorem anchored_reverse (k : α) (p r : Bits α)
    (h : ∀ i j, i ≠ j → r i j = (p i j ^^ nz k i j)) : Reversed p r := by
  refine ⟨fun i => decide (i = k), ?_⟩
  intro i j hij
  rw [h i j hij]
  unfold nz cut
  by_cases hi : i = k
  · have hj : j ≠ k := by grind
    simp [hi,hj]
  by_cases hj : j = k
  · simp [hi,hj]
  simp [hi,hj]

theorem parity_cut (k : V a b) (t : ℝ) (ht : 0 < t) (p : Bits (V a b)) :
    D k t p p = target a b t ∧
    ∀ r q, (∀ i j, i ≠ j → r i j = (p i j ^^ nz k i j)) →
      D k t p p ≤ D k t p q + D k t r q := by
  constructor
  · rw [D_eq,diag t ht]
  · intro r q h
    simp only [D_eq]
    exact reverse_triangle t ht p r q (anchored_reverse k p r h)

/-- Numerical ranks with the cut at rank 0. The reversed order fixes 0. -/
def orderBits (r : α → ℕ) : Bits α := fun i j => decide (r i < r j)
def revRank (N : ℕ) (r : α → ℕ) (i : α) := if r i = 0 then 0 else N - r i

omit [Fintype α] in
theorem revRank_bits (k : α) (N : ℕ) (r : α → ℕ) (h : Function.Injective r)
    (hr : ∀ i, r i < N) (hk : r k = 0) (i j : α) (hij : i ≠ j) :
    orderBits (revRank N r) i j = (orderBits r i j ^^ nz k i j) := by
  have neq : r i ≠ r j := h.ne hij
  have a₁ : i ≠ k ↔ r i ≠ 0 := by rw [← hk, h.ne_iff]
  have a₂ : j ≠ k ↔ r j ≠ 0 := by rw [← hk, h.ne_iff]
  have hi := hr i
  have hj := hr j
  simp only [orderBits, revRank, nz, a₁, a₂]
  split_ifs <;> rw [Bool.eq_iff_iff] <;> simp <;> grind

/-- The cost of a nonempty ordinary cut is at least |α|-1 unordered edges. -/
theorem cut_min (s : α → Bool) (h : ∃ i j, cut s i j = true) :
    2 * ((Fintype.card α : ℝ) - 1) ≤ cost (fun _ => 1) (cut s) := by
  let A := Finset.univ.filter fun i => s i = true
  let B := Finset.univ.filter fun i => s i = false
  have split : A ∪ B = Finset.univ := by ext i; cases e : s i <;> simp [A,B,e]
  have dis : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro i
    cases e : s i <;> simp [A,B,e]
  have card : (Fintype.card α : ℝ) = A.card + (B.card : ℝ) := by
    rw [← Nat.cast_add, ← Finset.card_union_of_disjoint dis, split, Finset.card_univ]
  obtain ⟨i,j,hij⟩ := h
  have ne : A.Nonempty ∧ B.Nonempty := by
    cases e : s i <;> cases f : s j <;> simp [cut,e,f] at hij
    · exact ⟨⟨j, by simp [A,f]⟩, ⟨i, by simp [B,e]⟩⟩
    · exact ⟨⟨i, by simp [A,e]⟩, ⟨j, by simp [B,f]⟩⟩
  have ha : (1:ℝ) ≤ A.card := by exact_mod_cast Finset.card_pos.mpr ne.1
  have hb : (1:ℝ) ≤ B.card := by exact_mod_cast Finset.card_pos.mpr ne.2
  have eq (x y : α) : (if x ≠ y ∧ cut s x y = true then (1:ℝ) * 1 else 0) =
      (if s x = true then (1:ℝ) else 0) * (if s y = false then 1 else 0) +
      (if s x = false then (1:ℝ) else 0) * (if s y = true then 1 else 0) := by
    by_cases e : x = y
    · subst y; cases f : s x <;> simp [cut,f]
    · cases f : s x <;> cases g : s y <;> simp [cut,e,f,g]
  unfold cost
  rw [card]
  simp_rw [eq, Finset.sum_add_distrib]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  change 2 * ((A.card : ℝ) + B.card - 1) ≤ (A.card : ℝ) * B.card + B.card * (A.card : ℝ)
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

/-- On reversed pairs, a nonempty parity vector has at least 2a+2b-1 pairs. -/
theorem reverse_nonempty (p r : Bits (V a b)) (h : Reversed p r)
    (s : V a b → Bool) (pos : ∃ i j, i ≠ j ∧ bit p r s i j = true) :
    2 * (2 * (a:ℝ) + 2 * b - 1) ≤ cost (fun _ => 1) (bit p r s) := by
  obtain ⟨d,hd⟩ := h
  let v := fun i => d i ^^ s i
  have eq (i j) (hij : i ≠ j) : bit p r s i j = cut v i j := by
    simp only [bit,hd i j hij,cut,v]
    generalize p i j = x, d i = u, d j = w, s i = y, s j = z
    revert x u w y z
    decide
  obtain ⟨i,j,ij,pos⟩ := pos
  rw [eq i j ij] at pos
  have hmin := cut_min v ⟨i,j,pos⟩
  have card : (Fintype.card (V a b) : ℝ) = 2 * a + 2 * (b:ℝ) := by
    simp [V]; ring
  rw [← card]
  refine le_trans hmin (le_of_eq ?_)
  unfold cost
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases e : x = y
  · simp [e]
  · rw [eq x y e]

#print axioms parity_cut
#print axioms reverse_nonempty
end
end Harborth.Bridge26
