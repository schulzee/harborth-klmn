import SixColumnDivision

/-! Six-column base, Theorem A2. The division argument uses grid values
and dual degree bounds. It does not require the quotients to be alternating. -/
namespace Harborth.SixColumn
noncomputable section
variable {K : Type} [Field K] {a n : ℕ}
abbrev Grid (n : ℕ) (K : Type) := Fin n → Fin n → Sq 6 K

structure Nodes (K : Type) [Field K] (n : ℕ) where
  s : Fin n → K
  c : Fin n → K
  u : Fin 6 → K
  b : Fin 6 → K
  hs : Function.Injective s
  hc : ∀ r, c r ≠ 0
  hu : Function.Injective u
  hb : ∀ i, b i ≠ 0

def slice (J : Grid n K) (i j : Fin 6) : Sq n K := fun r t => J r t i j
def Sym (J : Grid n K) : Prop := ∀ r t i j, J r t i j = J t r j i
def Cross (C : Grid n K) (J : Grid n K) : Prop :=
  ∀ r t i j, i ≠ j → r ≠ t → C r t i j ≠ 0 → J r t i j = 0
def Rows (W : Nodes K n) (J : Grid n K) (m : ℕ) : Prop :=
  ∀ t i j k, k < m → M W.s W.c (fun r => J r t i j) k = 0
def Cols (W : Nodes K n) (J : Grid n K) (m : ℕ) : Prop :=
  ∀ r t, Low W.u W.b (J r t) m
def Diag (J : Grid n K) : Prop := ∀ r t i, J r t i i = 0
def next (W : Nodes K n) (J : Grid n K) : Grid n K :=
  fun r t => quotient W.u W.b (J r t)
def raise (W : Nodes K n) (J : Grid n K) : Grid n K :=
  fun r t i j => (W.u i + W.u j) * J r t i j
def shift (W : Nodes K n) (J : Grid n K) : Grid n K :=
  fun r t i j => (W.s r + W.s t) * J r t i j

variable [CharP K 2] {J C : Grid n K} {W : Nodes K n} {m : ℕ}

lemma raise_next (h : Diag J) (W : Nodes K n) : raise W (next W J) = J := by
  funext r t i j
  exact (quotient_divides W.hu W.b (h r t) i j).symm

lemma Cols.next' (h : Cols W J m) (d : Diag J) :
    Cols W (next W J) (m+1) :=
  fun r t => quotient_low (h r t) W.hu W.hb (d r t)

lemma Sym.next' (s : Sym J) (h : Cols W J m) (hm : 4 ≤ m) (d : Diag J) :
    Sym (next W J) := by
  intro r t i j
  have he : J r t = Function.swap (J t r) := by funext i j; exact s _ _ _ _
  unfold next
  rw [he,quotient_flip (h t r) W.hu W.hb (by omega) (d t r)]

omit [CharP K 2] in
lemma Cross.next' (h : Cross C J) (W : Nodes K n) : Cross C (next W J) := by
  intro r t i j ij rt c
  simp [next,quotient,ij.symm,h r t i j ij rt c]

omit [CharP K 2] in
lemma Rows.next' (h : Rows W J m) : Rows W (next W J) m := by
  intro t i j k hk
  exact quotient_M (T := fun r => J r t) (fun i j => h t i j k hk) W.u W.b i j

/- The coefficient of s^a is independent of the second column, so
the first diagonal test eliminates that coefficient on the whole grid. -/
omit [CharP K 2] in
lemma Rows.improve (h : Rows W J a) (d : Diag J)
    (top : ∀ t i j, M W.s W.c (fun r => J r t i j) a =
        M W.s W.c (fun r => J r t i i) a) : Rows W J (a+1) := by
  intro t i j k hk
  by_cases hka : k = a
  · subst k; rw [top]; simp [M,d _ _ _]
  · exact h t i j k (by omega)

omit [CharP K 2] in
lemma Rows.shift' (h : Rows W J (a+1)) : Rows W (shift W J) a := by
  intro t i j k hk
  have e : M W.s W.c (fun r => shift W J r t i j) k =
      M W.s W.c (fun r => J r t i j) (k+1) +
        W.s t * M W.s W.c (fun r => J r t i j) k := by
    simp only [M,shift,pow_succ,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [e,h _ _ _ _ (by omega),h _ _ _ _ (by omega),mul_zero,add_zero]

lemma unshift (ha : 0 < a) (h : Rows W J a) (d : Diag (shift W J)) : Diag J := by
  intro r t i
  have off (r : Fin n) (ne : r ≠ t) : J r t i i = 0 :=
    (mul_eq_zero.mp (d r t i)).resolve_left fun z => ne (W.hs (CharTwo.add_eq_zero.mp z))
  by_cases ne : r = t
  · subst r
    have z := h t i i 0 ha
    unfold M at z
    rw [Finset.sum_eq_single t] at z
    · simpa [W.hc t] using z
    · intro x _ e; simp [off x e]
    · simp
  exact off r ne
end
end Harborth.SixColumn
