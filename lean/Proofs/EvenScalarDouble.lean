import EvenScalarSymmetry
namespace Harborth.EvenScalar.Grid
noncomputable section
variable {K : Type} [Field K] {a d i : ℕ} {J : Coeff K}

def quotient (F : ℕ → ℕ → K) (p q : ℕ) : K :=
  ∑ r ∈ Finset.range (q+1), F (p+1+r) (q-r)

theorem quotient_succ (F : ℕ → ℕ → K) (p q : ℕ) :
    quotient F p (q+1) = F (p+1) (q+1) + quotient F (p+1) q := by
  unfold quotient
  rw [Finset.sum_range_succ' _ (q+1),add_comm]
  simp only [Nat.sub_zero,Nat.add_zero,Nat.add_sub_add_right]
  congr 1
  exact Finset.sum_congr rfl fun r _ => by rw [show p+1+(r+1) = p+1+1+r by omega]

variable [CharP K 2]
theorem quotient_symm {F : ℕ → ℕ → K} (sym : ∀ p q, F p q = F q p)
    (diag : ∀ p, F p p = 0) (p q : ℕ) : quotient F p q = quotient F q p := by
  suffices le : ∀ p q, p ≤ q → quotient F p q = quotient F q p by
    rcases le_total p q with l|l
    · exact le _ _ l
    exact (le _ _ l).symm
  intro p q le
  induction q generalizing p with
  | zero => rw [show p = 0 by omega]
  | succ q ih =>
    by_cases hi : p = q+1
    · subst p; rfl
    rw [quotient_succ]
    by_cases eq : p = q
    · subst p; rw [diag,zero_add]
    rw [ih _ (by omega),quotient_succ F q p,sym,← add_assoc,CharTwo.add_self_eq_zero,zero_add]

omit [CharP K 2] in
theorem onQ_cap (s : StageCaps a d i J) {p q : ℕ} {x : K} (z : onQ a d J x p q ≠ 0) :
    p ≤ d ∧ p+q+3 ≤ 2*d := by
  obtain ⟨e,_,nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero z
  obtain ⟨h,_,w⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  have := Q_caps s (left_ne_zero_of_mul w)
  omega

def nextRows (G : Grid K (2*a) (2*d)) (J : Coeff K) : Rows K a :=
  fun r => quotient (onQ a d J (G.s r))

structure RowAlt (G : Grid K (2*a) (2*d)) (J : Coeff K) : Prop where
  sym : ∀ r p q, onQ a d J (G.s r) p q = onQ a d J (G.s r) q p
  diag : ∀ r p, onQ a d J (G.s r) p p = 0

variable {G : Grid K (2*a) (2*d)}
theorem RowAlt.support (t : G.RowAlt J) (s : StageCaps a d i J) :
    RowSupport d (G.nextRows J) := by
  have sym (r p q) : G.nextRows J r p q = G.nextRows J r q p :=
    quotient_symm (t.sym r) (t.diag r) p q
  have aux (r p q) (nz : G.nextRows J r p q ≠ 0) : p < d ∧ p+q+4 ≤ 2*d := by
    unfold nextRows quotient at nz
    obtain ⟨j,hj,z⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
    simp only [Finset.mem_range] at hj
    have := onQ_cap s z
    omega
  refine ⟨sym,?_⟩
  intro r p q nz
  have := aux r p q nz
  have := aux r q p (by rwa [sym])
  omega

open Harborth.Paper1 Harborth.Paper2 in
theorem rowAlt (ha : 3 ≤ a) (hd : 3 ≤ d) (ind : G.Independent)
    (T : Fin (2*a) → Tournament (Fin (2*d))) (s : StageCaps a d i J) (ex : Exchange J)
    {F : Coeff K} (st : StageA a d F (G.rowMoments T J)) : G.RowAlt J := by
  have col : EvenStage.Tri.Independent G.u := by
    intro i
    obtain ⟨D,_,h⟩ := ind (fun _ => 0) (fun j => if i = j then 1 else 0)
    exact ⟨D,h⟩
  have low (p : ℕ) (hp : p < d) (n : ℕ) (hn : n < 2*a) :
      G.rowMoments T J p p n = 0 := by
    rw [show n = n-a+min n a by omega,st p hp.le p hp _ (by omega) _ (by omega)
      (by omega),CharTwo.add_self_eq_zero]
  have sym := G.rowQuot_symm s ex
  have vanish := EvenStage.Tri.all_rows G.hs G.hu (by omega) col T sym (G.rowQuot_bound s) low
  constructor
  · intro r p q
    rcases le_total p q with l | l
    · exact onQ_le s ex _ _ _ l
    exact (onQ_le s ex _ _ _ l).symm
  intro r p
  by_cases lt : p < 2*d
  · exact EvenStage.Tri.diagonal_coeff G.hu (sym r) (T r) (vanish r) ⟨p,lt⟩
  by_contra z
  have := onQ_cap s z
  omega

#print axioms rowAlt
#print axioms RowAlt.support
end
end Harborth.EvenScalar.Grid
