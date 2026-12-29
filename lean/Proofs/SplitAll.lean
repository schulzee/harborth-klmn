import SplitAllEdit

/-! Card 142, Corollary 1, strip and full-list tests on the table
rectangles. No balance, nonemptiness or genericity hypothesis on the colours. -/
namespace Harborth.SplitAll
open Harborth.EvenScalar Harborth.EvenScalar.Grid Harborth.EvenStage.OddTwo.Star
open Harborth.Paper1 Finset Polynomial
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {n N a b p α : ℕ}
variable {x : Fin n → K} {y : Fin N → K} {Q : K → K → K → K}

/-- The restriction of the lift to each outer source line, its leading
coefficient, and the disjoint crossing equations along that line. -/
def Lines (α : ℕ) (x : Fin n → K) (y : Fin N → K) (B : Fin N → Bool) (C : Fin n → Bool)
    (Q : K → K → K → K) : Prop :=
  ∀ z i j, i ≠ j → ∃ F : K[X], F.natDegree ≤ α ∧ F.coeff α = Q (x i) (y z) (x j) ∧
    ∀ u, u ≠ z → entry K B C u z i j = 1 → F.eval (y u) = 0

omit [CharP K 2] in
theorem free (hy : Function.Injective y) {B : Fin N → Bool} {C : Fin n → Bool}
    (h : Lines α x y B C Q) {z : Fin N} (late : α < (before B z).card)
    (i j : Fin n) (hi : C i = C j) (less : i < j) :
    Q (x i) (y z) (x j) = 0 := by
  obtain ⟨F,hd,top,cross⟩ := h z i j less.ne
  have e : F = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero F
      (hy.comp (Subtype.val_injective (p:=fun u => u ∈ before B z)))
    · intro u
      obtain ⟨_,hb,lt⟩ := mem_filter.mp u.property
      exact cross _ lt.ne (crossing B C hb hi lt less)
    simp; omega
  rw [← top,e,coeff_zero]

omit [CharP K 2] in
theorem preserve (hy : Function.Injective y) {B : Fin N → Bool} {C : Fin n → Bool}
    (h : Lines α x y B C Q) {c : Fin N} {E : Finset (Fin N)}
    (late : ∀ z ∈ E, α < (before B z).card)
    (tests : Tests x y a b p (entry K B C c) Q) :
    Tests x y a b p (edit K B C c E) Q := by
  intro r l t hr hl ht
  rw [← tests r l t hr hl ht]
  refine sum_congr rfl fun z _ => congrArg (lagrangeWeight y z * y z ^ t * ·) ?_
  unfold localTest
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hz : z ∈ E
  · by_cases hij : C i = C j ∧ i < j
    · simp [tested,free hy h (late z hz) i j hij.1 hij.2]
    simp [edit,triangle,hij]
  simp [edit,hz]

theorem strip (hx : Function.Injective x) (hy : Function.Injective y)
    (size : a+b+3 = n) (quota : 2*(p+1) ≤ N) (cap : α+p+2 ≤ N)
    (box : Box a p b Q) (rep : ∀ u, Rep a b (fun s w => Q s u w))
    (B : Fin N → Bool) (C : Fin n → Bool) (c : Fin N)
    (lines : Lines α x y B C Q) (tests : Tests x y a b p (entry K B C c) Q) :
    Q = 0 := by
  obtain ⟨E,late,kill⟩ := edits (K:=K) (a:=a) (b:=b) B C c quota cap
  exact kill hx hy size box rep (preserve hy lines late tests)

variable {d m t : ℕ}

theorem row_strip {x : Fin (2*d) → K} {y : Fin (2*m+1) → K}
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hd : t+2 ≤ d) (hm : t+1 ≤ m)
    (box : Box (d+t-1) (m-t-1) (d-t-2) Q)
    (rep : ∀ u, Rep (d+t-1) (d-t-2) (fun s w => Q s u w))
    (B : Fin (2*m+1) → Bool) (C : Fin (2*d) → Bool) (c : Fin (2*m+1))
    (lines : Lines (m-1+t) x y B C Q)
    (tests : Tests x y (d+t-1) (d-t-2) (m-t-1) (entry K B C c) Q) :
    Q = 0 :=
  strip hx hy (by omega) (by omega) (by omega) box rep B C c lines tests

theorem col_strip {x : Fin (2*m+1) → K} {y : Fin (2*d) → K}
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hm : t+2 ≤ m) (hd : t+1 ≤ d)
    (box : Box (m+t) (d-t-1) (m-t-2) Q)
    (rep : ∀ u, Rep (m+t) (m-t-2) (fun s w => Q s u w))
    (B : Fin (2*d) → Bool) (C : Fin (2*m+1) → Bool) (c : Fin (2*d))
    (lines : Lines (d-1+t) x y B C Q)
    (tests : Tests x y (m+t) (m-t-2) (d-t-1) (entry K B C c) Q) :
    Q = 0 :=
  strip hx hy (by omega) (by omega) (by omega) box rep B C c lines tests

#print axioms strip
#print axioms row_strip
#print axioms col_strip
end
end Harborth.SplitAll
