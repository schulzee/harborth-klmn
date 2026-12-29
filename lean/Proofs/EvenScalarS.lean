import EvenScalarW
namespace Harborth.EvenScalar.Grid
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage
noncomputable section
variable {K : Type} [Field K] {a d : ℕ}

private theorem enlarge {m n : ℕ} (le : m ≤ n) (f : ℕ → K) (z : ∀ j ≥ m, f j = 0) :
    (∑ i : Fin m, f i.val) = ∑ i : Fin n, f i.val := by
  rw [Fin.sum_univ_eq_sum_range,Fin.sum_univ_eq_sum_range]
  apply Finset.sum_subset (Finset.range_mono le)
  exact fun i _ ni => z i (by simp at ni; omega)

theorem S_expand (hd : 3 ≤ d) {C : Coeff K} (cap : ∀ p q e h, C p q e h ≠ 0 → p ≤ d)
    (Z : ℕ → ℕ → ℕ → K) :
    S a d C Z =
      ∑ p : Fin (2*d), ∑ q : Fin (2*d), ∑ e : Fin (a+2), ∑ h : Fin (a+2),
        (if q < p then C p q e h else 0) * Z p q (e.val+h.val+1) := by
  let F (p q : ℕ) := ∑ e : Fin (a+2), ∑ h : Fin (a+2),
    if q < p then C p q e h * Z p q (e.val+h.val+1) else 0
  rw [show S a d C Z = ∑ p : Fin (2*d), ∑ q : Fin (2*d+2), F p q from
    enlarge (m := d+2) (by omega) (fun p => ∑ q : Fin (2*d+2), F p q) (by
      intro p hp
      have z (q e h) : C p q e h = 0 := by by_contra nz; have := cap _ _ _ _ nz; omega
      simp [F,z])]
  apply Finset.sum_congr rfl
  intro p _
  rw [← enlarge (m := 2*d) (n := 2*d+2) (by omega) (F p) (by
    intro q hq; simp [F,show ¬ q < p.val by omega])]
  simp only [F,Fin.lt_def,ite_mul,zero_mul]

variable {G : Grid K (2*a) (2*d)} (T : Fin (2*a) → Tournament (Fin (2*d)))

theorem S_tri [CharP K 2] (hd : 3 ≤ d)
    {C : Coeff K} (cap : ∀ p q e h, C p q e h ≠ 0 → p ≤ d)
    {f : Fin (2*a) → EvenStage.Tri K (2*d)}
    (sym : ∀ b, EvenStage.Tri.Sym (f b)) (bd : ∀ b, EvenStage.Tri.Bound (f b))
    (di : ∀ b p, f b p p = 0)
    (co : ∀ b p q, f b p q = ∑ e : Fin (a+2), ∑ h : Fin (a+2),
      C p q e h * (G.s b ^ e.val * G.s b ^ h.val)) :
    S a d C (EvenStage.Z T G.s G.u (fun b => EvenStage.Tri.value (f b))) =
      EvenStage.Tri.S T G.s G.u f := by
  have eq (b) : EvenStage.Tri.rowSq (T b) G.u (f b) = ∑ p, ∑ q,
      EvenStage.Tri.upper (f b) p q *
      response (T b) G.u (EvenStage.Tri.value (f b)) p.val q.val := by
    apply EvenStage.Tri.row_expansion G.hu (sym b) (bd b) _ (EvenStage.Tri.upper_eval (sym b) (di b))
    intro i j z
    exact bd b i j (by intro w; simp [EvenStage.Tri.upper,w] at z)
  rw [S_expand hd cap]
  simp only [EvenStage.Tri.S,eq,Finset.mul_sum]
  rw [Finset.sum_comm (f := fun b p => ∑ q, lagWt G.s b ^ 2 * G.s b *
    (EvenStage.Tri.upper (f b) p q * response (T b) G.u (EvenStage.Tri.value (f b)) p.val q.val))]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm (f := fun b q => lagWt G.s b ^ 2 * G.s b *
    (EvenStage.Tri.upper (f b) p q * response (T b) G.u (EvenStage.Tri.value (f b)) p.val q.val))]
  apply Finset.sum_congr rfl
  intro q _
  by_cases lt : q < p
  · simp only [EvenStage.Tri.upper,if_pos lt,co,EvenStage.Z,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm (f := fun b (e : Fin (a+2)) => ∑ h : Fin (a+2), lagWt G.s b ^ 2 * G.s b *
      (C p q e h * (G.s b ^ e.val * G.s b ^ h.val) *
      response (T b) G.u (EvenStage.Tri.value (f b)) p.val q.val))]
    apply Finset.sum_congr rfl
    intro e _
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun h _ => by ring
  simp [EvenStage.Tri.upper,lt]

#print axioms S_tri
end
end Harborth.EvenScalar.Grid
