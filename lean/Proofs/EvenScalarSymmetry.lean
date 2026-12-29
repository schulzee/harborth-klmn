import EvenScalarRows
namespace Harborth.EvenScalar.Grid
noncomputable section
variable {K : Type} [Field K] {a d i : ℕ} {J : Coeff K}

def Exchange (J : Coeff K) :=
  (∀ f e g h, J f e g h = J g h f e) ∧ (∀ f e, J f e f e = 0)

theorem Q_rec (s : StageCaps a d i J) (p q e h : ℕ) :
    Q d J p (q+1) e h = J (p+1) e (q+1) h + Q d J (p+1) q e h := by
  have z : J (p+1+1+(d+1)) e (q-(d+1)) h = 0 := by
    by_contra nz; have := s _ _ _ _ nz; omega
  unfold Q
  rw [Finset.sum_range_succ' _ (d+1),Finset.sum_range_succ (fun r =>
    if r ≤ q then J (p+1+1+r) e (q-r) h else 0) (d+1)]
  simp only [Nat.zero_le,if_true,Nat.sub_zero,Nat.add_le_add_iff_right,
    Nat.add_sub_add_right,z,ite_self,add_zero]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [show p+1+(r+1) = p+1+1+r by omega]

def onDiag (a : ℕ) (J : Coeff K) (x : K) (p q : ℕ) :=
  ∑ e : Fin (a+2), ∑ h : Fin (a+2), J p e q h * (x^e.val * x^h.val)

theorem flip (ex : Exchange J) (x : K) (p q : ℕ) :
    onDiag a J x p q = onDiag a J x q p := by
  unfold onDiag
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun h _ => by
    rw [ex.1,mul_comm (x^h.val)]

variable [CharP K 2]
theorem onDiag_zero (ex : Exchange J) (x : K) (p : ℕ) : onDiag a J x p p = 0 := by
  let l (e h : Fin (a+2)) := if e < h then J p e p h * (x^e.val * x^h.val) else 0
  have eq (e h : Fin (a+2)) : J p e p h * (x^e.val * x^h.val) = l e h + l h e := by
    rcases lt_trichotomy e h with lt|eq|gt
    · simp [l,lt,lt.asymm]
    · subst h; simp [l,ex.2]
    simp only [l,if_neg gt.asymm,if_pos gt,zero_add]
    rw [ex.1,mul_comm (x^e.val)]
  simp only [onDiag,eq,Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := l),CharTwo.add_self_eq_zero]

def onQ (a d : ℕ) (J : Coeff K) (x : K) (p q : ℕ) :=
  ∑ e : Fin (a+2), ∑ h : Fin (a+2), Q d J p q e h * (x^e.val * x^h.val)

omit [CharP K 2] in
theorem onQ_rec (s : StageCaps a d i J) (x : K) (p q : ℕ) :
    onQ a d J x p (q+1) = onDiag a J x (p+1) (q+1) + onQ a d J x (p+1) q := by
  simp only [onQ,onDiag,Q_rec s,add_mul,Finset.sum_add_distrib]

theorem onQ_le (s : StageCaps a d i J) (ex : Exchange J) (x : K)
    (p q : ℕ) (le : p ≤ q) : onQ a d J x p q = onQ a d J x q p := by
  induction q generalizing p with
  | zero => rw [show p = 0 by omega]
  | succ q ih =>
    by_cases hi : p = q+1
    · subst p; rfl
    rw [onQ_rec s]
    by_cases eq : p = q
    · subst p; rw [onDiag_zero ex,zero_add]
    rw [ih _ (by omega),onQ_rec s x q p,flip ex,← add_assoc,CharTwo.add_self_eq_zero,zero_add]

theorem rowQuot_symm (G : Grid K (2*a) (2*d)) (s : StageCaps a d i J) (ex : Exchange J)
    (r : Fin (2*a)) : EvenStage.Tri.Sym (G.rowQuot J r) := by
  intro p q
  rcases le_total p.val q.val with l | l
  · exact onQ_le s ex _ _ _ l
  exact (onQ_le s ex _ _ _ l).symm

#print axioms rowQuot_symm
end
end Harborth.EvenScalar.Grid
