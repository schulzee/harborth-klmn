import OddTwoStarDefs
import EvenStageLocalOrder
import FamilyMoments

namespace Harborth.EvenStage.OddTwo.Star
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenScalar.Grid Finset
noncomputable section
variable {K : Type} [Field K] {n N b L m : ℕ}

def Ordered (M : Fin n → Fin n → K) :=
  ∃ o : Equiv.Perm (Fin n), ∀ i j, i ≠ j → M (o i) (o j) = if i < j then 1 else 0

def Rep (L b : ℕ) (P : K → K → K) := ∃ f : BivPoly K L b, P = evalBiv f

lemma Rep.zero : Rep L b (fun _ _ => (0:K)) := by
  refine ⟨0,?_⟩
  funext x y
  simp [evalBiv]

lemma Rep.mono (c : K) (i j : ℕ) (hi : i ≤ L) (hj : j ≤ b) :
    Rep L b (fun x y => c * x^i * y^j) := by
  let r : Fin (L+1) := ⟨i,by omega⟩
  let s : Fin (b+1) := ⟨j,by omega⟩
  refine ⟨fun k l => if k = r ∧ l = s then c else 0,?_⟩
  funext x y
  simp [evalBiv,ite_and,ite_mul,r,s]

lemma Rep.sum {α : Type} [Fintype α] {P : α → K → K → K} (e : ∀ i, Rep L b (P i)) :
    Rep L b (fun x y => ∑ i, P i x y) := by
  choose f hf using e
  refine ⟨fun i j => ∑ k, f k i j,?_⟩
  funext x y
  simp only [hf,evalBiv,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

lemma detect [CharP K 2] {x : Fin n → K} (hx : Function.Injective x)
    {M : Fin n → Fin n → K} (o : Ordered M) (size : L+b+3 = n)
    {P : K → K → K} (rep : Rep L b P)
    (h : ∀ k l : ℕ, k ≤ b → l ≤ L → localTest x M P k l = 0) : P = 0 := by
  obtain ⟨v,ord⟩ := o
  let T : Tournament (Fin n) := {
    adj := fun i j => if v.symm i < v.symm j then 1 else 0
    irrefl := fun i => by simp
    complete := by
      intro i j ne
      rcases lt_or_gt_of_ne (v.symm.injective.ne ne) with h|h <;> simp [h,h.not_gt] }
  have m (i j) (ne : i ≠ j) : tourEntry (K:=K) (T.adj i j) = M i j := by
    have eq := ord _ _ (v.symm.injective.ne ne)
    simp only [Equiv.apply_symm_apply] at eq
    rw [eq]
    simp only [T];split <;> simp
  obtain ⟨f,rfl⟩ := rep
  have z : f = 0 := by
    apply (rowTest_iff T x).mp (transitive_any_order size T hx v (by simp [T]))
    apply row_zero_of_response
    intro k hk l hl
    rw [← h k l hk hl]
    simp only [response,localTest,tested,lagWt_eq_lagrangeWeight,CharTwo.sub_eq_add]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases e : i = j
    · simp [e,CharTwo.add_self_eq_zero]
    rw [m i j e]; ring
  simp [z,funext_iff,evalBiv]

lemma isolate {x : Fin N → K} (hx : Function.Injective x) {S : Finset (Fin N)}
    (small : S.card ≤ m) (f : Fin N → K)
    (test : ∀ t < m, ∑ j ∈ S, lagrangeWeight x j * x j^t * f j = 0)
    (j : Fin N) (hj : j ∈ S) : f j = 0 := by
  let g (j : Fin N) := if j ∈ S then lagrangeWeight x j * f j else 0
  have z (k : ℕ) (hk : k ≤ N - 1 - Sᶜ.card) : ∑ i, g i * x i ^ k = 0 := by
    rw [Finset.card_compl,Fintype.card_fin] at hk
    have pos := Finset.card_pos.mpr ⟨j,hj⟩
    rw [← test k (by omega),← Finset.sum_subset (subset_univ S) (by
      intro i _ h; simp [g,h])]
    exact Finset.sum_congr rfl fun i hi => by simp only [g,if_pos hi]; ring
  have w := Family.Moments.isolate hx g Sᶜ (by intro i hi; simp [g,mem_compl.mp hi]) z j
  rw [show g j = lagrangeWeight x j * f j by simp [g,hj]] at w
  exact (mul_eq_zero.mp w).resolve_left (lagrangeWeight_ne_zero hx j)

#print axioms isolate
#print axioms detect
end
end Harborth.EvenStage.OddTwo.Star
