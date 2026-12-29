import EvenStageExchange

namespace Harborth.EvenStage
open Harborth.Paper1
noncomputable section
variable {K : Type} [Field K] {m n a d L : ℕ}

def halfEval (J : Coeff K a d L) (u s v y : K) :=
  ∑ w, J w * (term w.val.1 u s * term w.val.2 v y)

theorem half_sum [CharP K 2] (J : Coeff K a d L) (u s v y : K) :
    halfEval J u s v y + halfEval J v y u s = eval J u s v y := by
  simp only [halfEval,eval,alt,← Finset.sum_add_distrib,sub_eq_add_neg,CharTwo.neg_eq]
  exact Finset.sum_congr rfl fun t _ => by ring

namespace Data

lemma zw_cyclic (D : Data K m n) {P : Pairing K m n} (hp : Path P)
    {f e : ℕ} (g h : ℕ) (hf : f+3 ≤ n) (he : e+3 ≤ m) :
    D.zwTest (EvenStage.lift D.matrix P) f e g h = 0 := by
  have aux {r t : ℕ} (hr : r+2 ≤ n) (ht : t+2 ≤ m) (i j) :
      D.prodTest (EvenStage.lift D.matrix P) r t i j = 0 :=
    lift_left hp _ _ (mon_cyclic D.hx D.hu hr ht)
  unfold zwTest
  rw [aux hf he,aux hf (by omega : e+2 ≤ m),aux (by omega : f+2 ≤ n) he,
    aux (by omega : f+2 ≤ n) (by omega : e+2 ≤ m)]
  simp

theorem automatic (b : ℕ) (D : Data K (2*a+b) (2*d))
    {P : Pairing K (2*a+b) (2*d)} (hp : Path P)
    (J : Coeff K a d L) (t l : ℕ) {c r k : ℕ}
    (hc : L < c) (hr : r+c < d) (hk : k+c < a+b) :
    (D.along P).key J r t k l = 0 := by
  rw [along,key_expand]
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [D.zw_cyclic hp _ _ (by omega) (by omega),
      D.zw_cyclic hp _ _ (by omega) (by omega)]
  simp

/-- Lemma 5(f), in the stronger version for any monomial satisfying (1). -/
theorem key_on_support (D : Data K (2*a) (2*d)) {P : Pairing K (2*a) (2*d)}
    (ho : orthogonal D.matrix) (adj : Adjacency D.matrix) (hp : Path P)
    {J : Coeff K a d L} (hJ : J ∈ (D.along P).space a d L 0)
    (r t k l : ℕ) (hs : caps L ((r:ℤ)-d+1) ((k:ℤ)-a+1) ((t:ℤ)-d+1) ((l:ℤ)-a+1)) :
    (D.along P).key J r t k l = 0 := by
  have h : (D.along P).Keys 0 J := hJ.2
  rcases half hs (by omega) with ⟨c,hc,cl,u,v,w,z⟩|⟨c,hc,cl,u,v,w,z⟩
  · exact h c.toNat (by omega) r t k l (by omega) (by omega) (by omega) (by omega)
  · rw [← key_exchange 0 D ho adj hp (J:=J) (c:=c.toNat) hJ.1
        (r:=t) (t:=r) (k:=l) (l:=k) (by omega) (by omega) (by omega) (by omega)]
    exact h c.toNat (by omega) t r l k (by omega) (by omega) (by omega) (by omega)

def halfTest (D : Data K m n) (J : Coeff K a d L) :=
  ∑ w, J w * D.key J w.val.1.1 w.val.2.1 w.val.1.2 w.val.2.2

theorem initial_half (D : Data K (2*a) (2*d)) {P : Pairing K (2*a) (2*d)}
    (ho : orthogonal D.matrix) (adj : Adjacency D.matrix) (hp : Path P)
    {J : Coeff K a d L} (hJ : J ∈ (D.along P).space a d L 0) :
    (D.along P).halfTest J = 0 := by
  refine Finset.sum_eq_zero fun w _ => ?_
  rw [key_on_support D ho adj hp hJ _ _ _ _ w.property.2.1, mul_zero]

#print axioms half_sum
#print axioms automatic
#print axioms key_on_support
#print axioms initial_half
end Data
end
end Harborth.EvenStage
