import SevenRowExchange
import SevenRowRawTrace
import SevenRowDivide
import SevenRowLocal
import SevenTrace

/-! K567 §5, row descent with seven rows. At each step only the original
member needs the tier equations. For each quotient, the preceding small
tests and diagonal tests supply the path equation of its oriented half. -/
namespace Harborth.BasePaper.Spoke.Seven
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage Finset
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {d i : ℕ}
set_option maxHeartbeats 2200000
variable (D : EvenStage.Data K 7 (2*d)) (r : Fin 7) (t : Fin (2*d))
variable {J : Coeff K 3 d 2} {W : Raw K d}

variable [CharP K 2] [Infinite K]

lemma eval_injective_zero (cap : CapsAt i J) (z : ∀ u s v y, eval J u s v y = 0) : J = 0 := by
  obtain ⟨W,_,_,ex,inj⟩ := row_expand cap
  have e : toBox W = 0 := by
    apply Extract.val_off
    intro u s v y _ _
    rw [← raw_box,← ex,z]
  apply inj
  funext p q
  exact congrFun (congrFun (congrFun (congrFun e p.1) q.1) p.2) q.2

variable (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
  (ind : D.JointIndependent) (hd : 3 ≤ d)

include ind hd in
lemma common_zero (cap : CapsAt i J)
    (row : (D.along (root r t)).RowTrace (a:=3) adj (eval J))
    (sm : Small (D.along (root r t)) (eval J)) : ∀ x s y, eval J x s y s = 0 := by
  obtain ⟨A,capA,sy,ex,_⟩ := row_expand cap
  have z : ∀ j u v, eval J u (D.x j) v (D.x j) = 0 := by
    refine local_zero (D.along (root r t)) adj ind hd _ ?_ ?_ row sm
    · rw [ex]
      exact fun _ => raw_trace hd capA sy _
    · intro u s
      simp [eval,EvenStage.alt,mul_comm]
  intro x s y
  rw [ex]
  exact (raw_deg capA x y).zero D.hx (by simp) (fun j => by rw [← ex,z]) s

include ho ind hd in
lemma produce_next (cap : CapsAt i J) (cross : D.Cross J)
    (row : (D.along (root r t)).RowTrace (a:=3) adj (eval J))
    (sm : Small (D.along (root r t)) (eval J)) :
    ∃ C : Coeff K 3 d 2, CapsAt (i+1) C ∧ D.Cross C ∧
      (D.along (root r t)).RowTrace (a:=3) adj (eval C) ∧
      Small (D.along (root r t)) (eval C) ∧
      ∀ u s v y, eval J u s v y = (s+y) * eval C u s v y := by
  have zero := common_zero D r t adj ind hd cap row sm
  have sq := square_of_trace (D.along (root r t)) row sm (fun j u v => zero u _ v)
  obtain ⟨W,div,cw,sy⟩ := row_divide hd cap zero
  have off (j k : Fin 7) (a b : Fin (2*d)) (jk : j ≠ k) (ab : a ≠ b)
      (bit : D.bit j a k b = true) : rawEval W (D.u a) (D.x j) (D.u b) (D.x k) = 0 := by
    have z := cross j a k b jk ab bit
    rw [div,← CharTwo.sub_eq_add] at z
    exact (mul_eq_zero.mp z).resolve_left (sub_ne_zero.mpr (D.hx.ne jk))
  have diag := local_diag D adj ind hd (rawEval W) (fun _ => raw_trace hd cw sy _)
    (diag_next D r t ho adj cw sy div sq) (by
      intro j k a b jk ab
      unfold EvenStage.Data.matrix
      split
      · next h => rw [off j k a b jk ab h,mul_zero]
      exact zero_mul _)
  obtain ⟨C,cc,eq⟩ := row_recover sy cw (fun u s =>
    (raw_deg cw u u).zero D.hx (by simp) (fun j => diag j u) s)
  rw [← eq] at div
  have cr : D.Cross C := by
    intro j a k b jk ab bit
    rw [eq,off j k a b jk ab bit]
  exact ⟨C,cc,cr,D.odd_trace_half (a:=3) r t ho adj ind cr (next_half D r t cap cc div sm sq),
    small_next D r t cc div sm,div⟩

include ho ind hd in
lemma exhausted (n : ℕ) (stop : 4 < i+n)
    (cap : CapsAt i J) (cross : D.Cross J)
    (row : (D.along (root r t)).RowTrace (a:=3) adj (eval J))
    (sm : Small (D.along (root r t)) (eval J)) : J = 0 := by
  induction n generalizing i J with
  | zero =>
    funext z
    by_contra ne
    have bound := (cap z ne).2.2.1
    omega
  | succ n ih =>
    obtain ⟨C,cc,cr,tr,low,div⟩ := produce_next D r t ho adj ind hd cap cross row sm
    have e := ih (i:=i+1) (by omega) cc cr tr low
    apply eval_injective_zero cap
    intro u s v y
    rw [div,e]
    simp [eval]

include ho adj ind hd in
theorem rowdown {C : Coeff K 3 d 2} (hC : C ∈ (D.along (root r t)).space 3 d 2 1)
    (top : ∀ z, C z ≠ 0 → z.val.1.1.val < d ∧ z.val.2.1.val < d) : C = 0 := by
  have cap : CapsAt 0 C := by
    intro z ne
    obtain ⟨hf,hg⟩ := top z ne
    have e := z.property
    simp only [orig,caps] at e
    unfold capSlot
    omega
  exact exhausted D r t ho adj ind hd 5 (by decide) cap hC.1
    (D.odd_trace (a:=3) r t ind ho adj hC) (small_start D r t cap hC.2)

#print axioms rowdown
end
end Harborth.BasePaper.Spoke.Seven
