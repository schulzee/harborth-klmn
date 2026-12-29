import EvenStageLocalOrder
/-! Card 202 Lemma 12. Separate at most a+1 active row labels and
apply the ordered test to each projected polynomial. -/
namespace Harborth.EvenScalar.Grid
open Harborth.Paper1 Harborth.Paper2
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d : ℕ}
variable (G : Grid K (2*a) (2*d)) (ψ : Fin (2*d) → Fin (2*a) → Fin (2*d) → K)

structure RowOrders where
  I : Finset (Fin (2*a))
  thin : I.card ≤ a+1
  L : Fin (2*a) → Fin (2*d) → Fin (2*d) → K
  clean : ∀ b, ∃ A B : Fin (2*d) → K, ∀ i j, i ≠ j → ψ i b j = L b i j + A i + B j
  outside : ∀ b ∉ I, L b = 0
  ord : ∀ b ∈ I, ∃ (T : Tournament (Fin (2*d))) (o : Equiv.Perm (Fin (2*d))),
    L b = orderedEntry T ∧ ∀ i j, T.adj (o i) (o j) = if i<j then 1 else 0

variable {ψ} (R : RowOrders ψ) {J : Coeff K}
omit [CharP K 2] in
lemma sparse_rows (I : Finset (Fin (2*a))) (thin : I.card ≤ a+1)
    (v : Fin (2*a) → K) (supp : ∀ b ∉ I, v b = 0)
    (z : ∀ l ≤ a, (∑ b, v b * G.s b ^ l) = 0) : v = 0 := by
  let e := (Fintype.equivFin I).symm
  let f : Fin (Fintype.card I) → Fin (2*a) := fun i => (e i).val
  have inj : Function.Injective f := Subtype.val_injective.comp e.injective
  have eq : v ∘ f = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (G.hs.comp inj)
    intro i
    rw [← z i.val (by have h := Fintype.card_coe I; omega)]
    apply Fintype.sum_of_injective f inj
    · intro b out
      have hb : b ∉ I := fun t => out ⟨e.symm ⟨b,t⟩,by simp [f]⟩
      rw [supp b hb,zero_mul]
    exact fun _ => rfl
  funext b
  by_cases t : b ∈ I
  · simpa [f] using congrFun eq (e.symm ⟨b,t⟩)
  exact supp b t

def localValue (k r m : ℕ) (J : Coeff K) (b : Fin (2*a)) :=
  lagrangeWeight G.s b * localTest G.u (R.L b)
    (fun u v => G.onRows J k u v (G.s b)) r m

include R in
theorem row_test_eq (s : Supported a d J) {c k r m : ℕ}
    (hc : 1 ≤ c) (hc' : c ≤ 2) (hk : k+c ≤ a) (hr : r < d-c) (hm : m < d+c) (l : ℕ) :
    G.rowBracket ψ J k r m l = ∑ b, G.localValue R k r m J b * G.s b^l := by
  unfold rowBracket rowMoment
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  obtain ⟨A,B,h⟩ := R.clean b
  rw [localValue,← local_clean G.hu G.col (G.row_slice s hc hc' hk (G.s b)) hc hr hm
    (fun i j => ψ i b j) (R.L b) A B h]
  simp only [localTest,Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by unfold tested; ring

include R in
theorem row_extend (s : Supported a d J) {c k : ℕ}
    (hc : 1 ≤ c) (hc' : c ≤ 2) (hk : k+c ≤ a)
    (z : ∀ r < d-c-1, ∀ m < d+c, ∀ l ≤ a, G.rowBracket ψ J k r m l = 0) :
    (∀ b ∈ R.I, (fun u v => G.onRows J k u v (G.s b)) = 0) ∧
    (∀ r < d-c, ∀ m < d+c, ∀ l, G.rowBracket ψ J k r m l = 0) := by
  have van (b) (hb : b ∈ R.I) : (fun u v => G.onRows J k u v (G.s b)) = 0 := by
    obtain ⟨T,o,eq,h⟩ := R.ord b hb
    apply local_detect G.hu (G.row_slice s hc hc' hk (G.s b)) T o h
    intro r hr m hm
    have all : G.localValue R k r m J = 0 := by
      apply G.sparse_rows R.I R.thin
      · intro i hi
        simp [localValue,R.outside i hi,localTest]
      intro l hl
      rw [← G.row_test_eq R s hc hc' hk (by omega) hm]
      exact z r hr m hm l hl
    have e : G.localValue R k r m J b = 0 := congrFun all b
    rw [localValue,eq] at e
    exact (mul_eq_zero.mp e).resolve_left (lagrangeWeight_ne_zero G.hs b)
  refine ⟨van,?_⟩
  intro r hr m hm l
  rw [G.row_test_eq R s hc hc' hk hr hm]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : b ∈ R.I
  · rw [localValue,van b hb]
    simp [localTest,tested]
  simp [localValue,R.outside b hb,localTest]

#print axioms row_extend
end
end Harborth.EvenScalar.Grid
