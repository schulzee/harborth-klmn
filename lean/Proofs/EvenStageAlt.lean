import EvenStageDual
import EvenStageDiagPath

/-! Card 202, Lemma 5(e). The successor is alternating. The previously
verified square of the predecessor handles the odd row moments. -/
namespace Harborth.EvenStage.OrderOne
open Harborth.Paper1 Harborth.Paper2 Harborth.Two Tri
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d N : ℕ} (D : Data K (2*a) (2*d))
    (r : Fin (2*a)) (t : Fin (2*d)) {P Q : Table K d d}

lemma diagonal_pair (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    (hd : 2 ≤ d) (cap : Caps a (N+1) Q) (sym : CoeffSym Q) (hc : Crossed D (W Q))
    (step : DivStep P Q) (prev : SymTests a d (Ftest D r t (W P)))
    (p : ℕ) (hp : p < d) (n : ℕ) (hn : n < 2*a) :
    Z (D.tournaments adj) D.x D.u (fun b => value (direct Q (D.x b))) p p n = 0 := by
  let k := n-n/2
  let l := n/2
  have hk : k ≤ a := by unfold k; omega
  have hl : l < a := by unfold l; omega
  have sum : k+l = n := by unfold k l; omega
  have h := diag_defect D r t ho adj cap hp hk hl
  simp only [Data.defect,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,
    flip_test cap sym,diag_path,diag_matrix D adj hd hc,sum] at h
  rw [sub_eq_zero.mp h]
  have e : k=l ∨ k=l+1 := by unfold k l; omega
  rcases e with z|z
  · rw [z,char2_add_self]
  rw [z]
  let B (i : ℕ) := if i = 0 then W P else W Q
  have steps : Steps 1 B := by
    intro i hi
    have : i = 0 := by omega
    subst i; exact step.eval
  have g (b c : ℕ) :
      gap (Ftest D r t (W Q)) l l b c = Ftest D r t (W P) b c l l :=
    gap_shift (x:=D.x) (u:=D.u) (P:=Pmask D r t) (V:=Vmask D r) steps
      (show 0 < 1 by omega) b c l l
  unfold E
  rw [add_add_add_comm]
  change gap (Ftest D r t (W Q)) l l (p+1) p + gap (Ftest D r t (W Q)) l l p (p+1) = 0
  rw [g,g]
  exact prev _ hp p hp l hl.le l hl.le (by omega)

theorem successor_alt [Infinite K] (ha : 2 ≤ a) (hd : 2 ≤ d)
    (axes : ∀ k l p q, Axis D.x D.u k l × Axis D.u D.x p q)
    (ind : Independent D.u)
    (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    {U : ℕ → Func K} {A : ℕ → Strip K a d} (forms : Forms N U A)
    (hc : Crossed D (U 0)) (keys : InitialKeys a d (Ftest D r t (U 0)))
    (hP : U N = W P) (cap : Caps a (N+1) Q) (sym : CoeffSym Q) (step : DivStep P Q) :
    Alt Q := by
  have squares := all_squares D r t ha hd axes ho adj forms hc keys
  have tier : tierZero a d (Ftest D r t (U 0)) := by
    intro k hk l hl p hp q hq
    exact keys 0 (by omega) p q k l hp hq hk hl
  have idn := identities D.hx D.hu axes forms.1 squares tier N le_rfl
  rw [hP] at idn
  have prev : SymTests a d (Ftest D r t (W P)) := by
    intro p hp q hq k hk l hl sum
    unfold Ftest
    rw [← idn p hp q hq k hk l hl sum]
    simp [rawZ,restricted,step.eval,char2_add_self]
  have cross : Crossed D (W Q) := by
    have c := crossed_division D forms.1 hc N le_rfl
    rw [hP] at c
    intro b i j y ne e hit
    have h := c b i j y ne e hit
    rw [step.eval,← char2_sub_eq_add] at h
    exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (D.hx.ne ne))
  have adj' : Adjacency D.transpose.matrix := by
    intro b i j y
    rw [add_comm]; exact adj i b y j
  let R := D.transpose.tournaments adj' t
  apply alt_of_rows ha hd D.hx D.hu R (D.tournaments adj) cap sym
  exact all_rows D.hx D.hu (by omega) ind (D.tournaments adj)
    (fun b => direct_sym cap sym (D.x b)) (fun b => direct_bound cap (D.x b))
    (diagonal_pair D r t ho adj hd cap sym cross step prev)

#print axioms successor_alt
end
end Harborth.EvenStage.OrderOne

