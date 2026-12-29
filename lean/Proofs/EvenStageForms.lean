import EvenStagePathSquare

/-! Card 202, Theorem A. The initial conditions on crossings and keys
propagate through every exact stage for which there is an oriented
alternating expansion with the stated degree caps. -/
namespace Harborth.EvenStage.OrderOne
open Harborth.Paper1 Harborth.Paper2 Tri
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d N : ℕ} (D : Data K (2*a) (2*d))
    (r : Fin (2*a)) (t : Fin (2*d))

def Orient (i : ℕ) (m : Pair a d) : Prop :=
  if i = 0 then ∃ c ≤ 1, m.1.1.val+c < d ∧ m.2.1.val < d+c ∧
    m.1.2.val+c < a ∧ m.2.2.val < a+c
  else m.1.1.val ≤ m.2.1.val ∧ m.1.2.val+i ≤ a ∧ m.2.2.val+i ≤ a ∧
    m.1.2.val+m.2.1.val+3+i ≤ a+d

def Forms (N : ℕ) (W : ℕ → Func K) (A : ℕ → Strip K a d) :=
  Steps N W ∧ (∀ i ≤ N, Bounds i (A i) (W i)) ∧
    ∀ i ≤ N, ∃ B : Half K a d, Represents B (W i) ∧ ∀ m, B m ≠ 0 → Orient i m

lemma crossed_division {W : ℕ → Func K} (steps : Steps N W) (hc : Crossed D (W 0)) :
    ∀ i ≤ N, Crossed D (W i) := by
  intro i
  induction i with
  | zero => exact fun _ => hc
  | succ i ih =>
    intro hi p j q k ne h z
    have e := ih (by omega) p j q k ne h z
    rw [steps i hi,← char2_sub_eq_add] at e
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (D.hx.ne ne))

theorem all_squares [Infinite K] (ha : 2 ≤ a) (hd : 2 ≤ d)
    (axes : ∀ k l p q, Axis D.x D.u k l × Axis D.u D.x p q)
    (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    {W : ℕ → Func K} {A : ℕ → Strip K a d} (forms : Forms N W A)
    (hc : Crossed D (W 0)) (keys : InitialKeys a d (Ftest D r t (W 0))) :
    Squares N W (D.tournaments adj) D.x D.u (Pmask D r t) (Vmask D r) := by
  obtain ⟨steps,bounds,reps⟩ := forms
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    obtain ⟨B,rep,orient⟩ := reps i hi
    apply square_rep D r t ho adj rep (crossed_division D steps hc i hi)
    intro m ne
    have h := orient m ne
    have cap := rep.1 m ne
    unfold good at cap
    cases i with
    | zero =>
      rw [Orient,if_pos rfl] at h
      obtain ⟨c,hc',hr,ht,hk,hl⟩ := h
      exact keys c hc' m.1.1 m.2.1 m.1.2 m.2.2 hr ht hk hl
    | succ j =>
      rw [Orient,if_neg (Nat.succ_ne_zero j)] at h
      have prev : Squares j W (D.tournaments adj) D.x D.u (Pmask D r t) (Vmask D r) :=
        fun k hk => ih k (by omega) (by omega)
      have next := next_terms ha hd D.hx D.hu axes bounds steps
        (P:=Pmask D r t) (V:=Vmask D r) keys (binary_mask D r t) hi prev
      unfold keyValue Ftest
      rw [gap_shift steps hi,gap_shift steps hi]
      exact next m.1.1 m.1.2 m.2.1 m.2.2 h.1 (by omega) cap.1 (by omega) (by omega) (by omega)

#print axioms all_squares
end
end Harborth.EvenStage.OrderOne

