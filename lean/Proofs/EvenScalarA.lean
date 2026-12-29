import EvenScalarRaw
namespace Harborth.EvenScalar.Grid
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d i : ℕ} {J L : EvenScalar.Coeff K}
variable (D : Data K (2*a) (2*d)) (r : Fin (2*a)) (t : Fin (2*d))
variable (ha : 3 ≤ a) (hd : 3 ≤ d)
variable (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
variable (ind : (grid D ha hd).Independent)
include ho ind
theorem stage_A (s : StageCaps a d i J) (ex : Exchange J)
    (cross : OrderOne.Crossed D (poly a d J))
    (ok : ∀ m : OrderTwo.Pair a d, entry J m ≠ 0 →
      OrderTwo.keyValue ((grid D ha hd).functional (OrderOne.Pmask D r t) (OrderOne.Vmask D r) J) m = 0 ∨
      OrderTwo.keyValue ((grid D ha hd).functional (OrderOne.Pmask D r t) (OrderOne.Vmask D r) J) m.swap = 0)
    (edge : ∀ k < a, ∀ p ≤ d, ∀ q < d,
      gap ((grid D ha hd).functional (OrderOne.Pmask D r t) (OrderOne.Vmask D r) J) k (a-1) p q =
      gap ((grid D ha hd).functional (OrderOne.Pmask D r t) (OrderOne.Vmask D r) J) k (a-1) q p) :
    StageA a d ((grid D ha hd).functional (OrderOne.Pmask D r t) (OrderOne.Vmask D r) J)
      ((grid D ha hd).rowMoments (D.tournaments adj) J) := by
  rw [tests_eq] at ok edge ⊢
  obtain ⟨A,rep,h⟩ := select_half s ex _ ok
  have sq := OrderTwo.square_rep D r t ho adj rep cross h
  rw [← (grid D ha hd).raw_restriction _ s ex hd]
  intro p hp q hq k hk l hl lt
  apply endpoint _ edge _ _ _ _ hp hq hk hl lt
  intro p hp q hq k hk l hl
  obtain ⟨⟨X⟩,⟨Y⟩⟩ := axes ind l k p q
  exact initial_derivatives X Y D.hx D.hu (by omega) (by omega) (by omega) (by omega) _ _ sq

theorem base_A (s : Supported a d J) (ex : Exchange J)
    (cross : OrderOne.Crossed D (poly a d J))
    (keys : AllTiers a d ((grid D ha hd).functional (OrderOne.Pmask D r t) (OrderOne.Vmask D r) J)) :
    StageA a d ((grid D ha hd).functional (OrderOne.Pmask D r t) (OrderOne.Vmask D r) J)
      ((grid D ha hd).rowMoments (D.tournaments adj) J) := by
  apply stage_A D r t ha hd ho adj ind s.start ex cross (tier_selection keys s)
  intro k hk p hp q hq
  have z : tierZero a d ((grid D ha hd).functional (OrderOne.Pmask D r t) (OrderOne.Vmask D r) J) := by
    intro e he h hh f hf g hg
    unfold gap
    rw [add_add_add_comm,keys 0 (by decide) f hf g hg e he h hh,CharTwo.add_self_eq_zero]
  exact z.symmetric k _ p q hk (by omega) hp hq

variable [Infinite K]
theorem next_A (s : StageCaps a d i J) (div : Divide J L) (ex : Exchange L)
    (cross : OrderOne.Crossed D (poly a d L))
    (st : StageA a d ((grid D ha hd).functional (OrderOne.Pmask D r t) (OrderOne.Vmask D r) J)
      ((grid D ha hd).rowMoments (D.tournaments adj) J))
    (half : LexHalf L (fun f g e h =>
      (grid D ha hd).functional (OrderOne.Pmask D r t) (OrderOne.Vmask D r) J (f+1) g e h +
      (grid D ha hd).functional (OrderOne.Pmask D r t) (OrderOne.Vmask D r) J f (g+1) e h)) :
    StageA a d ((grid D ha hd).functional (OrderOne.Pmask D r t) (OrderOne.Vmask D r) L)
      ((grid D ha hd).rowMoments (D.tournaments adj) L) := by
  let G := grid D ha hd
  apply stage_A D r t ha hd ho adj ind (div.caps s) ex cross
    (G.key_step _ _ (div.caps s) div half ex)
  intro k hk p hp q hq
  have z (b : Fin (2*a)) (u v : Fin (2*d)) : G.rowQuot J b u v = 0 :=
    quotient_zero s div (G.s b) u v
  have h := st p hp q hq k hk.le (a-1) (by omega) (by omega)
  have w : G.rowMoments (D.tournaments adj) J p q (k+(a-1)) = 0 := by
    simp [rowMoments,EvenStage.Z,response,EvenStage.Tri.value,z]
  rw [w] at h
  unfold gap
  rw [functional_div _ _ _ (div.caps s) div,functional_div _ _ _ (div.caps s) div]
  exact sub_eq_zero.mp (by rw [CharTwo.sub_eq_add]; exact h.symm)

#print axioms base_A
#print axioms next_A
end
end Harborth.EvenScalar.Grid
