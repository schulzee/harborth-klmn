import EvenStageBinary
/-! Exchange of the weighted keys in #202, Lemma 1. -/
namespace Harborth.EvenStage
open Module
noncomputable section
variable {K : Type} [Field K] {m n a d L : ℕ}
def Adjacency (B : Pairing K m n) : Prop :=
  ∀ p i q j, B p i q j - B q j p i = (if p = q then 1 else 0) + (if i = j then 1 else 0)

theorem flip_cycle {B : Pairing K m n} (adj : Adjacency B)
    (A C : EdgeVec K m n) (hc : cyclic C) :
    bil B A C = bil B C A := by
  unfold Adjacency at adj
  have eq (p i) : (∑ q, ∑ j, B p i q j * C q j) = ∑ q, ∑ j, B q j p i * C q j := by
    apply sub_eq_zero.mp
    simp only [← Finset.sum_sub_distrib,← sub_mul,adj,add_mul,Finset.sum_add_distrib,
      ← Finset.mul_sum,hc.1,mul_zero,zero_add]
    rw [Finset.sum_comm]
    simp [hc.2]
  unfold bil
  simp_rw [eq]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm_cycle]
  have sw (q) : (∑ p, ∑ i, ∑ j, A p i * (B q j p i * C q j)) =
      ∑ j, ∑ p, ∑ i, A p i * (B q j p i * C q j) := Finset.sum_comm_cycle
  simp_rw [sw]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

namespace Data
variable (D : Data K m n)
theorem prod_exchange {B P : Pairing K m n} (ho : orthogonal B) (adj : Adjacency B)
    (hp : Path P) {f e g h : ℕ} (h1 : f+g+3 ≤ 2*n) (h2 : e+h+3 ≤ 2*m)
    (h3 : f+h+3 ≤ n+m) (h4 : e+g+3 ≤ n+m) :
    D.prodTest B f e g h = D.prodTest (EvenStage.lift B P) f e g h +
      D.prodTest (EvenStage.lift B P) g h f e := by
  unfold prodTest
  rcases low_slot h1 h2 h3 h4 with ⟨u,v⟩|⟨u,v⟩
  · have c := mon_cyclic D.hx D.hu u v
    rw [lift_left hp _ _ c,zero_add,lift_right ho hp _ _ c,flip_cycle adj _ _ c]
  · have c := mon_cyclic D.hx D.hu u v
    rw [lift_right ho hp _ _ c,lift_left hp _ _ c,add_zero]

theorem zw_exchange {B P : Pairing K m n} (ho : orthogonal B) (adj : Adjacency B)
    (hp : Path P) {f e g h : ℕ} (h1 : f+g+4 ≤ 2*n) (h2 : e+h+4 ≤ 2*m)
    (h3 : f+h+5 ≤ n+m) (h4 : e+g+5 ≤ n+m) :
    D.zwTest B f e g h = D.zwTest (EvenStage.lift B P) f e g h +
      D.zwTest (EvenStage.lift B P) g h f e := by
  unfold zwTest
  rw [D.prod_exchange ho adj hp (f:=f+1) (e:=e+1) (g:=g) (h:=h)
        (by omega) (by omega) (by omega) (by omega),
      D.prod_exchange ho adj hp (f:=f+1) (e:=e) (g:=g) (h:=h+1)
        (by omega) (by omega) (by omega) (by omega),
      D.prod_exchange ho adj hp (f:=f) (e:=e+1) (g:=g+1) (h:=h)
        (by omega) (by omega) (by omega) (by omega),
      D.prod_exchange ho adj hp (f:=f) (e:=e) (g:=g+1) (h:=h+1)
        (by omega) (by omega) (by omega) (by omega)]
  abel

theorem key_cross {J : Coeff K a d L} (hc : D.Cross J) (r t k l : ℕ) :
    (D.replaceLift D.matrix).key J r t k l = 0 := by
  unfold key moment strip
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
  apply mul_eq_zero_of_right
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases u : p = q
  · simp [replaceLift,u]
  by_cases v : i = j
  · simp [replaceLift,v]
  by_cases h : D.bit p i q j = true
  · simp [replaceLift,hc p i q j u v h]
  · simp [replaceLift,matrix,h]

theorem key_exchange (b : ℕ) (D : Data K (2*a+b) (2*d))
    {P : Pairing K (2*a+b) (2*d)} (ho : orthogonal D.matrix)
    (adj : Adjacency D.matrix) (hp : Path P)
    {J : Coeff K a d L} (hc : D.Cross J) {c r t k l : ℕ}
    (hr : r+c < d) (ht : t < d+c) (hk : k+c < a+b) (hl : l < a+b+c) :
    (D.along P).key J r t k l = (D.along P).key J t r l k := by
  apply sub_eq_zero.mp
  rw [← D.key_cross hc r t k l,along,key_expand,key_expand,key_expand,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hw := w.property
  simp only [orig,caps] at hw
  rw [D.zw_exchange ho adj hp (by omega) (by omega) (by omega) (by omega),
      D.zw_exchange ho adj hp (by omega) (by omega) (by omega) (by omega)]
  ring

#print axioms flip_cycle
#print axioms key_exchange
end Data
end
end Harborth.EvenStage
