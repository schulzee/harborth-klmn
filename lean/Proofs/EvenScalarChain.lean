import EvenScalarComplete
namespace Harborth.EvenScalar.Grid
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d : ℕ}
variable (G : Grid K (2*a) (2*d)) (φ : Mask K (2*a) (2*d))

/-- Slot order is (f,e,g,h) for J, and (r,m,k,l) for F. -/
structure Sequence (K : Type) where
  J : ℕ → Coeff K
  F : ℕ → Coeff K
  P : ℕ → ℕ → ℕ → Tri K
  Z : ℕ → ℕ → ℕ → ℕ → ℕ → K

namespace Sequence
variable (R : Sequence K)

def E (i : ℕ) : Coeff K := fun f g e h => R.F i (f+1) g e h + R.F i f (g+1) e h
def U (a d i : ℕ) := part a d (R.J i) (d+1)
def D (a d i : ℕ) := part a d (R.J i) d
def First (i : ℕ) :=
  S a d (Q d (R.J i)) (R.Z i 0) = G.W φ (Q d (R.J i)) (R.P i 0)
def Second (i : ℕ) :=
  S a d (Q₂ d (R.J i)) (R.Z i 1) = G.W φ (Q₂ d (R.J i)) (R.P i 1)
def Done (i : ℕ) := R.First G φ i ∧ R.Second G φ i
def Before (i : ℕ) := ∀ j < i, R.Done G φ j
def Half (i : ℕ) := i = 0 ∨ ∃ j, i = j+1 ∧ LexHalf (R.J i) (R.E j)

/-- Inputs from #202 and the coefficient extractions in #204. Only
stages with all earlier squares proved are used. -/
structure Laws : Prop where
  zero : G.FirstData φ (R.J 0) (R.F 0) (R.P 0 0) (R.Z 0 0)
  caps : ∀ i, R.Before G φ i → StageCaps a d i (R.J i)
  st : ∀ i, R.Before G φ i → R.Half i → StageA a d (R.F i) (R.Z i 0)
  alt : ∀ i, R.Before G φ i → R.Half i → Alternating a (R.J i) (d-2)
  proj : ∀ i, R.Before G φ i → ∀ p ≤ d, ∀ q ≤ d, ∀ k, k+3 ≤ a+i → ∀ l,
    R.F i p q k l = G.mom φ (R.P i 0 p) q k l
  below : ∀ i, R.Before G φ i → ∀ p < d-2, R.P i 0 p = 0
  strip : ∀ i, R.Before G φ i → R.P i 0 (d-2) = R.U a d i
  next : ∀ i, R.Before G φ i → R.Half i → R.First G φ i →
    (∀ p < d-1, R.P i 1 p = 0) ∧ G.StageC φ (R.P i 1) (R.Z i 1)
  complete : ∀ i, R.Before G φ (i+1) →
    G.Complete φ (R.U a d (i+1)) (R.D a d (i+1)) (R.P i 1) (R.P i 2)
  all_zero : ∀ i, R.Before G φ (i+1) → R.Z i 0 = fun _ _ _ => 0
  horiz : ∀ i, R.Before G φ (i+1) → G.Horiz φ i (R.E i) (R.U a d (i+1)) (R.D a d (i+1))
  link : R.Before G φ 2 → ∀ f g e h, R.E 1 f g (e+1) h + R.E 1 f g e (h+1) = R.E 0 f g e h
  divide : ∀ i, R.Before G φ (i+1) → ∀ f e g h,
    R.J i f e g h = (if 0 < e then R.J (i+1) f (e-1) g h else 0) +
      (if 0 < h then R.J (i+1) f e g (h-1) else 0)

variable {G φ R}
omit [CharP K 2] in
theorem Before.mono {i j : ℕ} (h : R.Before G φ i) (le : j ≤ i) : R.Before G φ j :=
  fun k hk => h k (by omega)

omit [CharP K 2] in
theorem Laws.base (L : R.Laws G φ) : BaseShift a d (R.E 0) := by
  intro f hf g hg e he h hh
  exact L.zero.tiers 0 (by decide) e he h hh f hf g hg

variable (ha : 3 ≤ a) (hd : 3 ≤ d) (ind : G.Independent) (bin : Binary φ)
include ha ind bin
theorem Laws.boxes (L : R.Laws G φ) (i : ℕ) (b : R.Before G φ (i+1)) :
    G.Boxes φ (R.U a d (i+1)) (R.D a d (i+1)) :=
  (L.complete i b).boxes ha ind bin (L.caps _ b)

include hd
theorem Laws.half (L : R.Laws G φ) (i : ℕ) (b : R.Before G φ (i+1)) (h : R.Half i) :
    R.Half (i+1) := by
  refine .inr ⟨i,rfl,?_⟩
  have st := L.st i (b.mono (by omega)) h
  rw [L.all_zero i b] at st
  apply next_half ha hd (L.caps _ b) st (fun _ _ _ _ => rfl) (L.boxes ha ind bin i b)
    (L.horiz i b) (L.boxes ha ind bin 0 (b.mono (by omega))) (L.horiz _ (b.mono (by omega))) L.base
  · rintro rfl; rfl
  rintro rfl
  exact L.link b

omit hd in
theorem Laws.late (L : R.Laws G φ) (i : ℕ) (b : R.Before G φ (i+1)) (h : R.Half (i+1)) :
    G.LateData φ (i+1) (R.J (i+1)) (R.F (i+1)) (R.P (i+1) 0) (R.Z (i+1) 0) := by
  refine ⟨by omega,L.caps _ b,L.st _ b h,L.proj _ b,L.below _ b,?_,L.alt _ b h⟩
  rw [L.strip _ b]
  exact fun k hk m hm l hl => (L.boxes ha ind bin i b).u k hk m (by omega) l hl

variable [Infinite K]
theorem Laws.all (L : R.Laws G φ) (x : G.X φ (R.J 0) = 0) (n : ℕ) :
    R.Before G φ n ∧ R.Half n := by
  induction n with
  | zero => exact ⟨fun j hj => by omega,.inl rfl⟩
  | succ i ih =>
    obtain ⟨b,h⟩ := ih
    have first : R.First G φ i := by
      cases i with
      | zero =>
        rw [L.zero.first ha hd] at x
        exact sub_eq_zero.mp (by rw [CharTwo.sub_eq_add]; exact x)
      | succ j => exact (L.late ha ind bin j b h).first ha hd
    obtain ⟨low,c⟩ := L.next i b h first
    have second' : R.Second G φ i := second ha hd (L.caps _ b) low c
    have next : R.Before G φ (i+1) := by
      intro j hj
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lo|rfl
      · exact b j lo
      exact ⟨first,second'⟩
    exact ⟨next,L.half ha hd ind bin i next h⟩

theorem Laws.detect (L : R.Laws G φ) : G.X φ (R.J 0) = 0 ↔ R.J 0 = 0 := by
  refine ⟨fun x => ?_,fun z => z ▸ G.X_zero φ⟩
  have before (n : ℕ) := (L.all ha hd ind bin x n).1
  have descend (n : ℕ) (z : R.J n = 0) : R.J 0 = 0 := by
    induction n with
    | zero => exact z
    | succ i ih =>
      apply ih
      funext f e g h
      rw [L.divide i (before _) f e g h,z]
      simp
  apply descend (2*a)
  funext f e g h
  change _ = (0:K)
  by_contra nz
  have := L.caps (2*a) (before _) _ _ _ _ nz
  omega

#print axioms Laws.detect
end Sequence
end
end Harborth.EvenScalar.Grid
