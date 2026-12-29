import SpokeAlternationFixed

/-! K567 §4, Alternation. Restrict to one representative of each
exchange orbit and retain the polynomial and nonvanishing. -/
namespace Harborth.BasePaper.Spoke.Extract
open Harborth.EvenStage Harborth.Paper1 Harborth.Paper2 Finset
noncomputable section
variable {K : Type} [Field K] {a d L : ℕ} {J : Box K (d+L) (a+L)}
abbrev Slots (a d L : ℕ) := Slot a d L × Slot a d L

def takeCoeff (J : Box K (d+L) (a+L)) : Coeff K a d L :=
  fun t => J t.val.1.1 t.val.2.1 t.val.1.2 t.val.2.2

def oriented (J : Box K (d+L) (a+L)) (t : Slots a d L) :=
  if t.1.1.val < t.2.1.val ∨ (t.1.1.val = t.2.1.val ∧ t.1.2.val < t.2.2.val) then
    J t.1.1 t.2.1 t.1.2 t.2.2 else 0

lemma oriented_eq (cap : Support a d L J) (t : Slots a d L) (ne : oriented J t ≠ 0) :
    ∃ b : Atom a d L, b.val = t ∧ takeCoeff J b = oriented J t := by
  unfold oriented at *
  split at ne
  · next h =>
    refine ⟨⟨t,⟨?_,cap _ _ _ _ ne⟩⟩,rfl,?_⟩
    · omega
    · rw [if_pos h]; rfl
  · contradiction

lemma half_eq (cap : Support a d L J) (u s v y : K) :
    halfEval (takeCoeff J) u s v y =
    ∑ t : Slots a d L, oriented J t * (term t.1 u s * term t.2 v y) := by
  unfold halfEval
  apply Fintype.sum_of_injective (fun b : Atom a d L => b.val) Subtype.val_injective
  · intro t out
    have z : oriented J t = 0 := by
      by_contra ne
      obtain ⟨b,e,_⟩ := oriented_eq cap t ne
      exact out ⟨b,e⟩
    rw [z,zero_mul]
  · intro b
    have h := b.property.1
    dsimp at h
    unfold oriented
    rw [if_pos (by omega)]
    rfl

lemma splitJ (sym : Symm J) (diag : ∀ f e, J f f e e = 0) (t : Slots a d L) :
    oriented J t + oriented J t.swap = J t.1.1 t.2.1 t.1.2 t.2.2 := by
  rcases t with ⟨⟨f,e⟩,⟨g,h⟩⟩
  simp only [oriented,Prod.swap,sym g f h e]
  split <;> split
  · omega
  · rw [add_zero]
  · rw [zero_add]
  · have ef : f = g := by omega
    have ee : e = h := by omega
    rw [ef,ee,diag,zero_add]

lemma take_ne (sym : Symm J) (cap : Support a d L J) (diag : ∀ f e, J f f e e = 0)
    (ne : J ≠ 0) : takeCoeff J ≠ 0 := by
  intro eq
  have z (t : Slots a d L) : oriented J t = 0 := by
    by_contra bad
    obtain ⟨b,_,e⟩ := oriented_eq cap t bad
    exact bad (e.symm.trans (congrFun eq b))
  apply ne
  funext f g e h
  exact (splitJ sym diag ((f,e),(g,h))).symm.trans (by rw [z,z,zero_add];rfl)

lemma take_eval [CharP K 2] (sym : Symm J) (cap : Support a d L J) (diag : ∀ f e, J f f e e = 0)
    (u s v y : K) : eval (takeCoeff J) u s v y = val J u s v y := by
  rw [← half_sum,half_eq cap,half_eq cap]
  have sw : (∑ t : Slots a d L, oriented J t * (term t.1 v y * term t.2 u s)) =
      ∑ t : Slots a d L, oriented J t.swap * (term t.1 u s * term t.2 v y) := by
    refine Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun t => ?_
    simp only [Equiv.prodComm_apply,Prod.swap_swap]
    rw [mul_comm (term t.1 v y)]
    rfl
  rw [sw,← sum_add_distrib]
  simp only [← add_mul,splitJ sym diag,Fintype.sum_prod_type,term,val]
  refine sum_congr rfl fun f _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun g _ => sum_congr rfl fun e _ => sum_congr rfl fun h _ => by ring

theorem alternation [CharP K 2] (E : EvenStage.Data K (2*a+1) (2*d)) (P : Pairing K (2*a+1) (2*d))
    (ha : L ≤ a) (hd : L ≤ d) (pd : 0 < d) (hp : Path P) (ho : orthogonal E.matrix)
    (adj : Adjacency E.matrix) (ind : Tri.Independent E.x)
    (sym : Symm J) (cap : Support a d L J) (cross : CrossJ E J)
    (tests : Keys.Tests (E.along P) L (fun u s v y => (u+v)*(s+y)*val J u s v y)) :
    ∃ C : Coeff K a d L, (∀ u s v y, eval C u s v y = val J u s v y) ∧ (J ≠ 0 → C ≠ 0) := by
  have h := fixed_zero E P ha hd pd hp ho adj ind sym cap cross tests
  exact ⟨takeCoeff J,take_eval sym cap h,take_ne sym cap h⟩

#print axioms alternation
end
end Harborth.BasePaper.Spoke.Extract
