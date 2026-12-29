import EightAcrossRules

/-! §11. A rank test on any six occupied columns. This also counts
columns where the affine slice vanishes identically: assign any source
to such a column. Three identical evaluations force a global source. -/
namespace Harborth.EvenStage.Ten.Discrepancy
open Finset
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [Infinite K]

abbrev Slice (K : Type) := Fin 3 → Fin 2 → K

def atCol (P : Slice K) (u : K) := ∑ i, u ^ i.val • P i

def root (s : K) (v : Fin 2 → K) := v 0 + s * v 1

private def T (s : K) : (Fin 2 → K) →ₗ[K] (Unit → K) where
  toFun v _ := root s v
  map_add' v w := by funext; simp [root]; ring
  map_smul' c v := by funext; simp [root]; ring

omit [Infinite K] in
lemma two_roots {s t : K} (ne : s ≠ t) {v : Fin 2 → K}
    (a : root s v = 0) (b : root t v = 0) : v = 0 := by
  have z : v 1 = 0 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
    unfold root at a b
    linear_combination a - b
  funext i
  fin_cases i
  · simpa [root,z] using a
  · exact z

def occupied (x : Fin 9 → K) (u : Fin 10 → K) (P : Slice K) :=
  univ.filter fun j => ∃ p, root (x p) (atCol P (u j)) = 0

theorem fixed (F : Subfield K) (x : Fin 9 → K) (u : Fin 10 → K)
    (hx : Function.Injective x) (xf : ∀ p, x p ∈ F) (hu : AlgebraicIndependent F u)
    (P : Slice K) (hp : P ≠ 0) (size : 6 ≤ (occupied x u P).card) :
    ∃ p, ∀ v, root (x p) (atCol P v) = 0 := by
  let S := occupied x u P
  have src : ∀ j : Fin 10, ∃ p, j ∈ S → root (x p) (atCol P (u j)) = 0 := by
    intro j
    by_cases hj : j ∈ S
    · obtain ⟨p,hp⟩ := (mem_filter.mp hj).2
      exact ⟨p,fun _ => hp⟩
    exact ⟨0,fun h => (hj h).elim⟩
  choose c hc using src
  let g := fun j => T (x (c j))
  have gf (j) (v : Fin 2 → K) (h : ∀ i, v i ∈ F) (_ : Unit) : root (x (c j)) v ∈ F :=
    F.add_mem (h 0) (F.mul_mem (xf _) (h 1))
  have eq (j) (hj : j ∈ S) : g j (∑ i, u j ^ i.val • P i) = 0 := funext fun _ => hc j hj
  obtain ⟨j,_,big⟩ := Eight.heavy F u hu g gf P hp S size eq c
    (fun a _ b _ ne v h k => two_roots (hx.ne ne) (congrFun h ()) (congrFun k ()))
  have large : 3 ≤ (S.filter fun i => g j = g i).card := by
    refine big.trans (card_le_card ?_)
    intro i hi
    simp only [mem_filter] at hi; obtain ⟨hs,e⟩ := hi
    exact mem_filter.mpr ⟨hs,by simp [g,e]⟩
  have z := Eight.fixed_map u g P (fun _ => 0) S
    (by intro a h; simpa using eq a h) (g j) hu.injective large
  refine ⟨c j,fun v => ?_⟩
  change g j (∑ i, v ^ i.val • P i) () = 0
  rw [map_sum]
  simp [map_smul,z]

#print axioms fixed
end
end Harborth.EvenStage.Ten.Discrepancy
