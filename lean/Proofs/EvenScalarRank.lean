import FamilyMoments
/-! #204, Theorem 6: explicit linear independence criterion for the
three-dimensional moment box (G). Bounds below are numbers of powers,
so the degenerate zero-row case includes the empty support. -/
namespace Harborth.EvenScalar
open Harborth.Family.Moments
open scoped Classical
variable {K : Type} [Field K] {N M : ℕ}

theorem sparse {x : Fin N → K} (hx : Function.Injective x) (v : Fin N → K)
    (s : Finset (Fin N)) (outside : ∀ i, i ∉ s → v i = 0)
    {B : ℕ} (cap : s.card ≤ B)
    (h : ∀ k < B, ∑ i, v i * x i ^ k = 0) : ∀ i, v i = 0 := by
  by_cases empty : s = ∅
  · exact fun i => outside _ (by simp [empty])
  apply isolate hx v sᶜ
  · exact fun i hi => outside i (Finset.mem_compl.mp hi)
  intro k hk
  rw [Finset.card_compl,Fintype.card_fin] at hk
  have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty)
  have le : s.card ≤ N := by simpa using Finset.card_le_univ s
  exact h k (by omega)

abbrev Mask (K : Type) (N M : ℕ) := Fin N → Fin N → Fin M → K

def Tests (s : Fin N → K) (u : Fin M → K) (A B C : ℕ) (v : Mask K N M) :=
  ∀ k < A, ∀ m < B, ∀ l < C,
    (∑ q, (∑ p, (∑ j, v p q j * u j ^ m) * s p ^ k) * s q ^ l) = 0

def Rank (s : Fin N → K) (u : Fin M → K) (A B C : ℕ)
    (S : Fin N → Fin N → Fin M → Prop) :=
  ∀ v : Mask K N M, (∀ p q j, ¬ S p q j → v p q j = 0) →
    Tests s u A B C v → ∀ p q j, v p q j = 0

theorem rank_of_counts {s : Fin N → K} {u : Fin M → K} {A B C : ℕ}
    (hs : Function.Injective s) (hu : Function.Injective u)
    (S : Fin N → Fin N → Fin M → Prop)
    (r : Finset (Fin N)) (p : Fin N → Finset (Fin N))
    (c : Fin N → Fin N → Finset (Fin M))
    (nr : r.card ≤ C) (np : ∀ q, (p q).card ≤ A) (nc : ∀ i q, (c i q).card ≤ B)
    (cover : ∀ i q j, S i q j → q ∈ r ∧ i ∈ p q ∧ j ∈ c i q) :
    Rank s u A B C S := by
  intro v outside h
  have first (k) (hk : k < A) (m) (hm : m < B) (q) :
      (∑ i, (∑ j, v i q j * u j ^ m) * s i ^ k) = 0 := by
    refine sparse hs (fun q => ∑ i, (∑ j, v i q j * u j ^ m) * s i ^ k) r ?_ nr
      (h k hk m hm) q
    intro y hy
    have z (i j) := outside i y j (fun t => hy (cover i y j t).1)
    simp [z]
  have second (m) (hm : m < B) (q i) : (∑ j, v i q j * u j ^ m) = 0 := by
    refine sparse hs (fun i => ∑ j, v i q j * u j ^ m) (p q) ?_ (np q)
      (fun k hk => first k hk m hm q) i
    intro y hy
    have z (j) := outside y q j (fun t => hy (cover y q j t).2.1)
    simp [z]
  intro i q j
  exact sparse hu (v i q) (c i q) (fun y hy => outside i q y (fun t => hy (cover i q y t).2.2))
    (nc i q) (fun m hm => second m hm q i) j

#print axioms rank_of_counts
end Harborth.EvenScalar
