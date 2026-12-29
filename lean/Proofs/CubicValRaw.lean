import CubicValRow
namespace Harborth.BasePaper.Spoke.Cubic.Val
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage
noncomputable section
variable {k L : Type} [Field k] [Field L] [Algebra k L]
variable {u : Fin 8 → k} {s : Fin 11 → L} {T : Fin 11 → Tournament (Fin 8)}
variable {f : Fin 11 → Tri L 8} {c : L} {ρ : Fin 4 → L}
variable (k)
def mainPart (s : Fin 11 → L) (c : L) (i : Fin 11) := lagrangeWeight s i * (c * s i^3)
def highEq (s : Fin 11 → L) (c : L) (ρ : Fin 4 → L) :=
  ∃ (A : Fin 11 → k) (B : Fin 11 → Fin 4 → k), A 1 ≠ 0 ∧
    ∑ i, lagrangeWeight s i * (A i • mainPart s c i + ∑ j, B i j • ρ j) = 0
def midEq (s : Fin 11 → L) (c : L) (ρ : Fin 4 → L) :=
  ∀ t, ∃ (F : Fin 10 → k) (G : Fin 10 → Fin 4 → k),
    s 0 * ρ t + ∑ i : Fin 10, s i.succ * (F i • mainPart s c i.succ + ∑ j, G i j • ρ j) = 0

variable {k} [CharP k 2] (hu : Function.Injective u) (ind : SixColumn.Independent u)
variable (V : ∀ i, Valid u (T i) (f i) (lagrangeWeight s i) (mainPart s c i) ρ)
include hu ind V
theorem high_eq
    (allmom : ∀ p q : ℕ, p+q ≤ 6 → (∑ i, lagrangeWeight s i ^2 *
      test3 (algebraMap k L ∘ u) (T i) (f i) p q) = 0) : highEq k s c ρ := by
  obtain ⟨p,q,a,b,hp,e,n⟩ := (V 1).choose_test hu ind
  have choose (i : Fin 11) : ∃ (A : k) (B : Fin 4 → k),
      Decomp ρ (mainPart s c i) (lagrangeWeight s i *
        test3 (algebraMap k L ∘ u) (T i) (f i) p q) A B ∧ (i = 1 → A ≠ 0) := by
    by_cases h : i=1
    · subst i; exact ⟨a,b,e,fun _ => n⟩
    obtain ⟨A,B,g⟩ := (V i).test3_rep hu ind p q
    exact ⟨A,B,g,fun z => (h z).elim⟩
  choose A B rep using choose
  refine ⟨A,B,(rep 1).2 rfl,Eq.trans ?_ (allmom p q hp)⟩
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← show lagrangeWeight s i * test3 _ _ _ p q = _ from (rep i).1]
  ring

theorem mid_eq (kmom : ∀ b j, (∑ i, lagrangeWeight s i * s i * f i b j) = 0) :
    midEq k s c ρ := by
  intro t
  choose F G e using fun i : Fin 10 => (V i.succ).test_rep hu ind (T 0) t
  refine ⟨F,G,?_⟩
  have h := probe_moment (algebraMap k L ∘ u) (T 0) f 4 t.val 1 _ kmom
  have one (i) : probe (algebraMap k L ∘ u) (T 0) (f i) 4 t.val 1 = test (algebraMap k L ∘ u) (T 0) (f i) 4 t.val := by simp [probe,test]
  simp only [one] at h
  rw [Fin.sum_univ_succ] at h
  refine Eq.trans ?_ h
  congr 1
  · rw [← (V 0).high t]; ring
  refine Finset.sum_congr rfl fun i _ => ?_
  have eq := e i
  unfold Decomp at eq
  rw [← eq]; ring
#print axioms high_eq
#print axioms mid_eq
end
end Harborth.BasePaper.Spoke.Cubic.Val

