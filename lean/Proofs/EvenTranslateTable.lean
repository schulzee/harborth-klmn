import EvenTranslateDefs

/-! Card 202, Lemma 4. Convert the output of the two translations
into a coefficient table. The outer polynomial variable is the second
row variable. Coefficients beyond either finite row range are zero. -/
namespace Harborth.EvenStage.OrderOne.Shift
open Harborth.Two Harborth.Paper1 Polynomial
noncomputable section
variable {K : Type} [Field K] {a d : ℕ}

private def collect {R : Type} [CommRing R] (v : I a → R) : R[X] :=
  ∑ i : I a, monomial i.val (v i)

private lemma collect_at {R : Type} [CommRing R] (v : I a → R) (i : I a) :
    (collect v).coeff i.val = v i := by
  rw [collect,finsetSum_coeff,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp
  · intro j _ h
    simp [coeff_monomial,show j.val ≠ i.val from fun e => h (Fin.ext e)]

private lemma collect_out {R : Type} [CommRing R] (v : I a → R) {e : ℕ} (h : a < e) :
    (collect v).coeff e = 0 := by
  rw [collect,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  simp [coeff_monomial,show j.val ≠ e by omega]

def toTable (A : Array4 K d a) : Table K d d :=
  fun i j => collect (fun l : I a => collect (fun k : I a => A i j k l))

lemma toTable_at (A : Array4 K d a) (i j : I d) (k l : I a) :
    OrderOne.coeff (toTable A) i k.val j l.val = A i j k l := by
  rw [OrderOne.coeff,toTable,collect_at,collect_at]

lemma toTable_out (A : Array4 K d a) (i j : I d) {k l : ℕ} (h : a < k ∨ a < l) :
    OrderOne.coeff (toTable A) i k j l = 0 := by
  unfold OrderOne.coeff toTable
  by_cases b : a < l
  · rw [collect_out _ b,coeff_zero]
  · let p : I a := ⟨l,by omega⟩
    change ((collect (fun v : I a => collect (fun u : I a => A i j u v))).coeff p.val).coeff k = _
    rw [collect_at,collect_out _ (by omega)]

lemma toTable_val (A : Array4 K d a) (x y z w : K) :
    W (toTable A) x z y w = val A x y z w := by
  simp only [W,toTable,collect,evalBiv,eval_finsetSum,eval_monomial,
    eval_mul,eval_pow,eval_C,val,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  ring

theorem table (A : Array4 K d a) (ne : A ≠ 0) (alt : Alt4 A)
    (cap : ∀ i j k l, A i j k l ≠ 0 →
      colFirst 1 ((i.val:ℤ)-d+1) ((k.val:ℤ)-a+1) ((j.val:ℤ)-d+1) ((l.val:ℤ)-a+1)) :
    ∃ P : Table K d d, P ≠ 0 ∧ Translated a P ∧ Alt P ∧
      ∀ x y z w, W P x z y w = val A x y z w := by
  refine ⟨toTable A,?_,?_,⟨?_,?_⟩,toTable_val A⟩
  · intro e
    apply ne
    funext i j k l
    rw [← toTable_at A i j k l,e]
    simp [OrderOne.coeff]
  · intro i k j l h
    have b : ¬(a < k ∨ a < l) := fun q => h (toTable_out A i j q)
    let u : I a := ⟨k,by omega⟩
    let v : I a := ⟨l,by omega⟩
    exact cap i j u v (by rwa [← toTable_at A i j u v])
  · intro i k j l
    by_cases b : a < k ∨ a < l
    · rw [toTable_out A i j b,toTable_out A j i b.symm]
    let u : I a := ⟨k,by omega⟩
    let v : I a := ⟨l,by omega⟩
    exact (toTable_at A i j u v).trans ((alt.1 i j u v).trans (toTable_at A j i v u).symm)
  · intro i k
    by_cases b : a < k
    · exact toTable_out A i i (Or.inl b)
    let u : I a := ⟨k,by omega⟩
    exact (toTable_at A i i u u).trans (alt.2 i u)

#print axioms table
end
end Harborth.EvenStage.OrderOne.Shift
