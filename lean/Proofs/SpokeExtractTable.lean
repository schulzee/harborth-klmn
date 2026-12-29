import SpokeExtractPrimitive
import SpokeExtractBox
namespace Harborth.BasePaper.Spoke.Extract
open Harborth.ParallelSmallOdd Pencil Coupled NoPole Finset Polynomial
noncomputable section
variable {K : Type} [Field K] {a d h L m n : ℕ}
set_option maxHeartbeats 1600000

def colExp (L : ℕ) (p : Index a d h) : Fin (d+L+1) := Fin.ofNat _ (fx p)
def rowExp (L : ℕ) (p : Index a d h) : Fin (a+L+1) := Fin.ofNat _ (ey p)

lemma exact_exp {p : Index a d h} (hp : h ≤ p.k+L) :
    (colExp L p).val = fx p ∧ (rowExp L p).val = ey p := by
  have := p.hk
  simp only [colExp,rowExp,Fin.val_ofNat,fx,ey]
  constructor <;> apply Nat.mod_eq_of_lt <;> omega

def term (L : ℕ) (A : MatrixU K a d h) (p q : Index a d h) :
    Box K (d+L+1) (a+L+1) :=
  fun f g e b => if f = colExp L p ∧ g = colExp L q ∧ e = rowExp L p ∧ b = rowExp L q
    then A p q else 0

def table (L : ℕ) (A : MatrixU K a d h) : Box K (d+L+1) (a+L+1) :=
  ∑ p, ∑ q, term L A p q

lemma table_symm (A : MatrixU K a d h) (sy : ∀ p q, A p q = A q p) :
    Symm (table L A) := by
  intro f g e b
  simp only [table,Finset.sum_apply,term]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [sy q p]
  simp only [and_comm,and_left_comm]

variable {A : MatrixU K a d h}
def Active (L : ℕ) (A : MatrixU K a d h) :=
  ∀ p q, A p q ≠ 0 → h ≤ p.k + L ∧ h ≤ q.k + L ∧ 2*h < p.k+q.k

lemma table_caps (act : Active L A) : Caps a d L (table L A) := by
  intro f g e b ne
  simp only [table,Finset.sum_apply] at ne
  obtain ⟨p,_,np⟩ := exists_ne_zero_of_sum_ne_zero ne
  obtain ⟨q,_,nt⟩ := exists_ne_zero_of_sum_ne_zero np
  unfold term at nt
  split at nt
  next he =>
    obtain ⟨rfl,rfl,rfl,rfl⟩ := he
    obtain ⟨hp,hq,hs⟩ := act p q nt
    rw [(exact_exp hp).1,(exact_exp hp).2,(exact_exp hq).1,(exact_exp hq).2]
    have := p.hk
    have := p.hj
    have := q.hk
    have := q.hj
    unfold fx ey
    omega
  next => contradiction
lemma table_ne (act : Active L A) (nz : ∃ p q, A p q ≠ 0) : table L A ≠ 0 := by
  obtain ⟨p,q,ne⟩ := nz
  obtain ⟨hp,hq,_⟩ := act p q ne
  have uniq {i j : Index a d h} (hi : h ≤ i.k+L) (hj : h ≤ j.k+L)
      (x : colExp L i = colExp L j) (y : rowExp L i = rowExp L j) : i = j := by
    apply fx_ey_injective
    · rw [← (exact_exp hi).1,← (exact_exp hj).1,x]
    · rw [← (exact_exp hi).2,← (exact_exp hj).2,y]
  intro z
  have e := congrFun (congrFun (congrFun (congrFun z (colExp L p)) (colExp L q))
    (rowExp L p)) (rowExp L q)
  simp only [table,Finset.sum_apply,Pi.zero_apply] at e
  rw [sum_eq_single_of_mem p (mem_univ _),sum_eq_single_of_mem q (mem_univ _)] at e
  · exact ne (by simpa [term] using e)
  · intro j _ hj
    unfold term
    split
    next he =>
      by_contra hn
      exact hj (uniq hq (act p j hn).2.1 he.2.1 he.2.2.2).symm
    next => rfl
  · intro i _ hi
    apply sum_eq_zero
    intro j _
    unfold term
    split
    next he =>
      by_contra hn
      exact hi (uniq hp (act i j hn).1 he.1 he.2.2.1).symm
    next => rfl
lemma val_total {ι : Type} (S : Finset ι) (T : ι → Box K m n) (u s v y : K) :
    val (∑ i ∈ S, T i) u s v y = ∑ i ∈ S, val (T i) u s v y := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [val]
  | insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi,← ih]
    simp only [val,Pi.add_apply,add_mul,sum_add_distrib]

lemma table_val (act : Active L A) (u s v y : K) :
    val (table L A) u s v y = initial A u s v y := by
  simp only [table,val_total,initial]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  by_cases ne : A p q = 0
  · simp [val,term,ne]
  obtain ⟨hp,hq,_⟩ := act p q ne
  simp [val,term,ite_mul,ite_and,(exact_exp hp).1,(exact_exp hp).2,
    (exact_exp hq).1,(exact_exp hq).2]
end
end Harborth.BasePaper.Spoke.Extract
