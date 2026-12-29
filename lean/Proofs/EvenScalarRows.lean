import EvenScalarDiagonal
namespace Harborth.EvenScalar.Grid
open Harborth.Paper1 Harborth.Paper2
noncomputable section
variable {K : Type} [Field K] {a d i : ℕ} {J : Coeff K}
variable (G : Grid K (2*a) (2*d))

def rowQuot (J : Coeff K) (r : Fin (2*a)) : EvenStage.Tri K (2*d) :=
  fun p q => ∑ e : Fin (a+2), ∑ h : Fin (a+2),
    Q d J p q e h * (G.s r ^ e.val * G.s r ^ h.val)

theorem rowQuot_eq (s : StageCaps a d i J) (hd : 3 ≤ d) (r : Fin (2*a))
    (p q : Fin (2*d)) (hp : d-2 ≤ p.val) :
    G.rowQuot J r p q = diag a J p q (G.s r) := by
  simp only [rowQuot,Q_eq s hd p hp,diag]

theorem rowQuot_bound (s : StageCaps a d i J) (r : Fin (2*a)) :
    EvenStage.Tri.Bound (G.rowQuot J r) := by
  intro p q z
  by_contra t
  apply z
  apply Finset.sum_eq_zero
  intro e _
  apply Finset.sum_eq_zero
  intro h _
  have w : Q d J p q e h = 0 := by by_contra nz; have := Q_caps s nz; omega
  rw [w,zero_mul]

def rowMoments (T : Fin (2*a) → Tournament (Fin (2*d))) (J : Coeff K) :=
  EvenStage.Z T G.s G.u (fun b => EvenStage.Tri.value (G.rowQuot J b))

theorem rowQuot_diagonal [CharP K 2] (ha : 3 ≤ a) (hd : 3 ≤ d) (ind : G.Independent)
    (T : Fin (2*a) → Tournament (Fin (2*d))) (s : StageCaps a d i J)
    (sym : ∀ r, EvenStage.Tri.Sym (G.rowQuot J r)) {F : Coeff K}
    (st : StageA a d F (G.rowMoments T J)) : Alternating a J (d-2) := by
  have col : EvenStage.Tri.Independent G.u := by
    intro i
    obtain ⟨D,_,h⟩ := ind (fun _ => 0) (fun j => if i = j then 1 else 0)
    exact ⟨D,h⟩
  have low (p : ℕ) (hp : p < d) (n : ℕ) (hn : n < 2*a) :
      G.rowMoments T J p p n = 0 := by
    rw [show n = n-a+min n a by omega,st p hp.le p hp _ (by omega) _ (by omega)
      (by omega),CharTwo.add_self_eq_zero]
  have vanish := EvenStage.Tri.all_rows G.hs G.hu (by omega) col T sym (G.rowQuot_bound s) low
  let p : Fin (2*d) := ⟨d-2,by omega⟩
  let q : Fin (2*d) := ⟨d-1,by omega⟩
  apply G.diagonal_from_rows s ha hd
  · intro r
    have z := EvenStage.Tri.diagonal_coeff G.hu (sym r) (T r) (vanish r) p
    rw [G.rowQuot_eq s hd r p p le_rfl] at z
    exact z
  intro r
  have z := sym r p q
  rw [G.rowQuot_eq s hd r p q le_rfl,G.rowQuot_eq s hd r q p (show d-2 ≤ d-1 by omega)] at z
  exact z

#print axioms rowQuot_diagonal
end
end Harborth.EvenScalar.Grid
