import Harborth.Tables.Cycles
import Harborth.UpperBound.AffineArcs
import Harborth.Drawings.PairIndex

/-!
# The table of a drawing
Each drawing gives a table with (B1) (`Drawing.table`). The table has at most as many crossings as
the drawing (`table_le`). If the edges cross at each common point, its crossings are the pairs of
independent edges with an odd number of common points (`table_odd`). Paper: Lemma `lem:table`.
-/

namespace Harborth.Drawing
noncomputable section
open Upper Transport
open scoped Classical
variable {l m n : ℕ} (D : Drawing l m n) {e d : Edge l m n}

def carry (e : Edge l m n) (v : Vertex l m n) : Bit :=
  turn (fun x => coord (D.path e x) - coord (D.pos v)) 0 1

def corner (u v : Vertex l m n) : Bit := twist (coord (D.pos u) - coord (D.pos v))

def back (e : Edge l m n) (v : Vertex l m n) : Bit :=
  D.carry e v + (D.corner (ends e).1 v + D.corner (ends e).2 v)

def bit (e d : Edge l m n) : Bit :=
  D.carry e (ends d).1 + D.carry e (ends d).2 +
  (D.back d (ends e).1 + D.back d (ends e).2)

lemma corner_sum {u v : Vertex l m n} (ne : u ≠ v) :
    D.corner u v + D.corner v u = 1 := by
  unfold corner
  rw [← neg_sub (coord (D.pos u)) (coord (D.pos v))]
  exact twist_sum (sub_ne_zero.mpr (coord.injective.ne (D.inj.ne ne)))

lemma diagonal (e : Edge l m n) : D.bit e e = 1 := by
  have h := D.corner_sum (u := (ends e).1) (v := (ends e).2) (Straight.diff_ends e)
  have same (v) : D.corner v v = twist 0 := by simp [corner]
  simp only [bit,back,same]
  grind

lemma adj (ne : e ≠ d) (h : ¬Independent e d) : D.bit e d + D.bit d e = 1 := by
  have he : (ends e).1 ≠ (ends e).2 := Straight.diff_ends e
  have hd : (ends d).1 ≠ (ends d).2 := Straight.diff_ends d
  have fwd : (ends e).1 = (ends d).1 → (ends e).2 ≠ (ends d).2 :=
    fun a b => ne (Straight.ends_inj (Prod.ext a b))
  have rev : (ends e).1 = (ends d).2 → (ends e).2 ≠ (ends d).1 := Straight.no_reverse e d
  have cs (u v : Vertex l m n) : D.corner u v + D.corner v u = if u = v then 0 else 1 := by
    split
    · next h => rw [h]; exact CharTwo.add_self_eq_zero _
    · next h => exact D.corner_sum h
  have a := cs (ends e).1 (ends d).1
  have b := cs (ends e).1 (ends d).2
  have c := cs (ends e).2 (ends d).1
  have k := cs (ends e).2 (ends d).2
  unfold bit back
  unfold Independent at h
  grind

lemma reverse_transport {v : Vertex l m n} (a : v ≠ (ends e).1) (b : v ≠ (ends e).2) :
    turn (fun x => coord (D.pos v) - coord (D.path e x)) 0 1 = D.back e v := by
  have ht := turn_neg zero_le_one
    (show Continuous (fun x => coord (D.path e x) - coord (D.pos v)) by fun_prop)
    (fun x _ => D.path_avoid a b x)
  simpa only [neg_sub,path_start,path_finish,back,corner,carry] using ht

/-- For independent edges the bit is the index on the parameter square. -/
theorem bit_index (h : Independent e d) :
    D.bit e d = index (diff (D.path e) (D.path d)) 0 1 0 1 := by
  unfold index diff
  simp only [path_start,path_finish,D.reverse_transport h.1 h.2.1,
    D.reverse_transport h.2.2.1 h.2.2.2]
  rfl

lemma symm (h : Independent e d) : D.bit e d = D.bit d e := by
  have hd : Independent d e := ⟨h.1.symm,h.2.2.1.symm,h.2.1.symm,h.2.2.2.symm⟩
  rw [D.bit_index h,D.bit_index hd,D.index_symm h]

lemma products (x y : Edge l m n → Bit) (hx : IsCycle x) (hy : IsCycle y) :
    ∑ e, ∑ d, x e * y d * D.bit e d = 0 := by
  have cancel (z w : Edge l m n → Bit) (hw : IsCycle w)
      (p : Edge l m n → Vertex l m n → Bit) :
      ∑ e, ∑ d, z e * w d * (p e (ends d).1 + p e (ends d).2) = 0 := by
    refine Finset.sum_eq_zero fun e _ => ?_
    simp only [mul_assoc, ← Finset.mul_sum]
    exact (congrArg (z e * ·) (Cycles.annihilate (src := fun d => (ends d).1)
      (dst := fun d => (ends d).2) hw (p e))).trans (mul_zero _)
  have tr := cancel y x hx D.back
  rw [Finset.sum_comm] at tr
  simp_rw [mul_comm (y _) (x _)] at tr
  unfold bit
  simp only [mul_add (x _ * y _) (D.carry _ _ + D.carry _ _), Finset.sum_add_distrib]
  rw [cancel x y hy D.carry,tr,add_zero]

/-- The table of a drawing satisfies (B1). -/
def table : Table l m n where
  bit := D.bit
  diag := D.diagonal
  adj _ _ ne h := D.adj ne h
  symm _ _ h := D.symm h
  cycles := D.products

/-- A bit one of two independent edges gives a common point. -/
theorem table_le : D.table.crossings ≤ D.crossings := by
  unfold Table.crossings Drawing.crossings
  apply Nat.div_le_div_right
  refine Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun d _ => ?_
  split
  · next h =>
    obtain ⟨sep,one⟩ := h
    rw [if_neg (independent_ne sep)]
    have ne : index (diff (D.path e) (D.path d)) 0 1 0 1 ≠ 0 := by
      rw [← D.bit_index sep]
      have one' : D.bit e d = 1 := one
      rw [one']
      exact one_ne_zero
    have fin : (D.meetings e d).Finite :=
      (D.finite e d (independent_ne sep)).subset Set.sdiff_subset
    exact (Set.ncard_pos fin).mpr (D.meet_of_index sep ne)
  · exact Nat.zero_le _

/-- If the edges cross at each common point, the table counts the odd pairs. -/
theorem table_odd (ht : D.Transverse) : D.table.crossings = D.oddPairs := by
  unfold Table.crossings oddPairs
  congr 1
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => ?_
  have iff : Independent e d ∧ D.table.bit e d = 1 ↔
      Independent e d ∧ (D.meetings e d).ncard % 2 = 1 := by
    refine and_congr_right fun h => ?_
    change D.bit e d = 1 ↔ _
    rw [D.bit_index h,D.parity ht h, ← (ZMod.val_injective 2).eq_iff,ZMod.val_natCast,ZMod.val_one]
  simp only [iff]

end
end Harborth.Drawing
