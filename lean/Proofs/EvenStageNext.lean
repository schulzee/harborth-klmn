import EvenStageExtend

/-! Card 202, §4, the next half. If the previous square holds then
every lexicographically oriented term of the next stage passes its
half test, including the exceptional (d-2,d) column pair. -/
namespace Harborth.EvenStage.OrderOne
open Harborth.Paper1 Harborth.Paper2
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d N : ℕ} {x : Fin (2*a) → K}
    {u : Fin (2*d) → K} {P : Mask K a d} {V : Vertical K a d} {T : Fin (2*a) → Tournament (Fin (2*d))}

def NextTerms (a d i : ℕ) (F : Tests K) :=
  ∀ f e g h : ℕ, f ≤ g → g ≤ d → f+g+2 ≤ 2*d →
    e+i+1 ≤ a → h+i+1 ≤ a → e+g+4+i ≤ a+d → E F f g e h = 0

def SymTests (a d : ℕ) (F : Tests K) :=
  ∀ p ≤ d, ∀ q < d, ∀ k ≤ a, ∀ l ≤ a, k+l < 2*a → F p q k l + F q p k l = 0

omit [CharP K 2] in
lemma zero_horizontal {F : Tests K} {A : Strip K a d}
    (sym : SymTests a d F) (strip : StripTests x u P A F)
    (bit : ∀ b c i, P b c i ^ 2 = P b c i) :
    horizontalSq x u (masked x u P A) = 0 := by
  rw [← reconstruct x u P A bit]
  refine Finset.sum_eq_zero fun q _ => Finset.sum_eq_zero fun e _ =>
    Finset.sum_eq_zero fun h _ => ?_
  by_cases z : A q e h = 0
  · rw [z,zero_mul]
  obtain ⟨hq,he,hh,first,second⟩ := strip q e h z
  have eq := sym (d-1) (by omega) q.val (by omega) e.val (by omega) (h.val+1)
    (by omega) (by omega)
  rw [first,second,add_zero] at eq
  rw [eq,mul_zero]

theorem next_terms [Infinite K] (ha : 2 ≤ a) (hd : 2 ≤ d)
    (hx : Function.Injective x) (hu : Function.Injective u)
    (axes : ∀ k l p q, Axis x u k l × Axis u x p q)
    {W : ℕ → Func K} {A : ℕ → Strip K a d}
    (bounds : ∀ i ≤ N, Bounds i (A i) (W i))
    (steps : Steps N W) (keys : InitialKeys a d (tests x u P V (W 0)))
    (bit : ∀ b c i, P b c i ^ 2 = P b c i) {i : ℕ} (hi : i < N)
    (squares : Squares i W T x u P V) :
    NextTerms a d i (tests x u P V (W i)) := by
  have tier : tierZero a d (tests x u P V (W 0)) := by
    intro k hk l hl r hr t ht
    exact keys 0 (by omega) r t k l hr ht hk hl
  have idn := identities hx hu axes (fun j hj => steps j (by omega : j < N)) squares tier i le_rfl
  have sym : SymTests a d (tests x u P V (W i)) := by
    intro p hp q hq k hk l hl sum
    rw [← idn p hp q hq k hk l hl sum]
    simp [rawZ,restricted,steps i hi,char2_add_self]
  have B := bounds i hi.le
  have zero := zero_horizontal sym (strip_tests hx hu hd P V B) bit
  intro f e g h fg gd tot ea ha' cross
  by_cases same : f=g
  · subst g
    exact sym (f+1) (by omega) f (by omega) e (by omega) h (by omega) (by omega)
  by_cases edge : f = d-2
  · have hk : e+2 ≤ a+i := by omega
    rw [E,show f+1=d-1 by omega,top_probe hx hu hd P V B _ _ _ hk,
      cyclic_sum hx hu P V B _ _ _ _ (by omega) hk,add_zero]
    exact extended_eleven hx hu axes B (bounds (i+1) hi) (steps i hi) P bit zero
      g e h gd (by omega) (by omega)
  by_cases top : g = d
  · rw [E,cyclic_sum hx hu P V B _ _ _ _ (by omega) (by omega),
      cyclic_sum hx hu P V B _ _ _ _ (by omega) (by omega),zero_add]
  exact (low_tests hx hu bounds steps keys).vanish ha i f g e h hi.le
    (by omega) (by omega) (by omega) (by omega)

#print axioms next_terms
end
end Harborth.EvenStage.OrderOne

