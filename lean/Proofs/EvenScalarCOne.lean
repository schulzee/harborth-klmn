import EvenScalarS
namespace Harborth.EvenScalar.Grid
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d i : ℕ}
variable {G : Grid K (2*a) (2*d)} {φ : Mask K (2*a) (2*d)}
variable {ψ : Fin (2*d) → Fin (2*a) → Fin (2*d) → K}
variable (T : Fin (2*a) → Tournament (Fin (2*d)))
variable {J : ℕ → Coeff K}

theorem S_raw {f : Fin (2*a) → EvenStage.Tri K (2*d)}
    (Q : Fin (2*a) → K → K → K)
    (div : ∀ b u v, EvenStage.Tri.value (f b) u v = (u+v) * Q b u v) :
    EvenStage.Tri.S T G.s G.u f = rawS G.s G.u (liftedRow T G.u Q) := by
  simp only [EvenStage.Tri.S,EvenStage.Tri.rowSq,rawS,liftedRow,Finset.mul_sum,
    CharTwo.sub_eq_add,div]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun r _ =>
    Finset.sum_congr rfl fun t _ => ?_
  have e : (tourEntry (K:=K) ((T b).adj r t))^2 = tourEntry (K:=K) ((T b).adj r t) := by
    simp [tourEntry]
  rw [mul_pow (_ * _) (Q b _ _),mul_pow (tourEntry _),e]
  unfold factor; ring

def pad (B : Rows K a) (r : Fin (2*a)) : EvenStage.Tri K (2*d) := fun p q => B r p q

omit [CharP K 2] in
theorem pad_value (hd : 3 ≤ d) {B : Rows K a} (s : RowSupport d B) (r : Fin (2*a)) (u v : K) :
    EvenStage.Tri.value (pad B r : EvenStage.Tri K (2*d)) u v =
      ∑ p : Fin d, u^p.val * rowQ d B r p v := by
  have eq : EvenStage.Tri.value (pad B r : EvenStage.Tri K (2*d)) u v =
      line (2*d) (fun p => line (2*d) (B r p) v) u := by
    simp only [EvenStage.Tri.value,pad,line,Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  rw [eq,line_cut (m := d) (by omega) _ _ (by
    intro p hp
    have z (q : ℕ) : B r p q = 0 := by by_contra nz; have := s.cap _ _ _ nz; omega
    simp [line,z])]
  apply Finset.sum_congr rfl
  intro p _
  dsimp only
  rw [line_cut (m := d) (n := 2*d) (by omega) (B r p) v (by
    intro q hq; by_contra nz; have := s.cap _ _ _ nz; omega)]
  exact mul_comm _ _

theorem C_one (ha : 3 ≤ a) (hd : 3 ≤ d) (ind : G.Independent) (bin : Binary φ)
    (s : StageCaps a d i (J i)) (ex : Exchange (J i))
    (st : StageA a d (G.functional φ ψ (J i)) (G.rowMoments T (J i)))
    (eq : (G.run φ ψ T J).First G φ i) : G.StageC φ (G.P₁ (J i)) (G.moments T J i 1) := by
  have t := rowAlt ha hd ind T s ex st
  let Q' : Fin (2*a) → K → K → K := fun b =>
    EvenStage.Tri.value (pad (G.nextRows (J i)) b : EvenStage.Tri K (2*d))
  have sq : rawS G.s G.u (liftedRow T G.u Q') =
      G.horizontal φ (part a d (J i) d) (part a d (J i) (d+1)) := by
    rw [← G.W_one φ s hd]
    change S a d (Q d (J i)) (G.rowMoments T (J i)) = G.W φ (Q d (J i)) (G.P₀ (J i)) at eq
    rw [← eq]
    have h := S_tri (G := G) T hd (C := Q d (J i)) (fun p q e h nz => (Q_caps s nz).1)
      (G.rowQuot_symm s ex) (G.rowQuot_bound s) (fun b p => t.diag b p)
      (fun _ _ _ => rfl)
    unfold rowMoments
    rw [h,S_raw T Q' (fun b u v => by
      dsimp only [Q']; rw [pad_value hd (t.support s),t.value s hd])]
  have c := stage_C ind bin _ _ T Q' sq
  intro p hp q hq k hk l hl
  have h := c p hp q hq k hk l hl
  rw [G.projected_one hd _ p hp,G.projected_one hd _ q hq.le] at h
  exact h

#print axioms C_one
end
end Harborth.EvenScalar.Grid
