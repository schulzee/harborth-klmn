import EvenStageLocalSlice
/-! Separable modifications of local ordered masks do not affect the
ordinary bracket on a polynomial of complementary bidegrees. -/
namespace Harborth.EvenScalar.Grid
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {n a d : ℕ}

def tested (P : K → K → K) (r m : ℕ) (u v : K) :=
  (u+v)*P u v*(u^r*v^m)

omit [CharP K 2] in
lemma tested_deg {r m c : ℕ} {P : K → K → K}
    (s : Slice d c P) (hc : 1 ≤ c) (hr : r < d-c) (hm : m < d+c) :
    Box (2*d-2) 0 (2*d-2) (fun u _ v => tested P r m u v) := by
  rcases s with rfl|⟨h,Q,rfl,cap⟩
  · simp only [tested,Pi.zero_apply,mul_zero,zero_mul]
    exact ⟨fun _ _ => Deg.konst _,fun _ _ => Deg.konst _,fun _ _ => Deg.konst _⟩
  have box : Box (d-1) 0 (d-c-2) (fun u _ v => evalBiv Q u v) := by
    unfold evalBiv
    apply Box.sum
    intro i
    apply Box.sum
    intro j
    by_cases z : Q i j = 0
    · simp only [z,zero_mul]
      exact ⟨fun _ _ => Deg.konst _,fun _ _ => Deg.konst _,fun _ _ => Deg.konst _⟩
    have := cap i j z
    simpa only [pow_zero,mul_one,mul_assoc] using
      ((Box.konst (Q i j)).mul (Box.powers i.val 0 j.val) (g:=d-1) (h:=0) (i:=d-c-2) (by omega) (by omega) (by omega))
  have br : 1+(d-1)+r ≤ 2*d-2 := by omega
  have bm : 1+(d-c-2)+m ≤ 2*d-2 := by omega
  simpa only [tested,pow_zero,mul_one] using
    ((Box.w.mul box (le_refl _) (le_refl _) (le_refl _)).mul (Box.powers r 0 m)
      br (by decide : 0+0+0 ≤ 0) bm)

def localTest (u : Fin n → K) (M : Fin n → Fin n → K) (P : K → K → K) (r m : ℕ) :=
  ∑ i, ∑ j, lagrangeWeight u i * lagrangeWeight u j * M i j * tested P r m (u i) (u j)

lemma local_clean {u : Fin (2*d) → K} (hu : Function.Injective u) (hd : 2 ≤ 2*d)
    {r m c : ℕ} {P : K → K → K} (s : Slice d c P) (hc : 1 ≤ c) (hr : r < d-c) (hm : m < d+c)
    (M L : Fin (2*d) → Fin (2*d) → K) (A B : Fin (2*d) → K)
    (clean : ∀ i j, i ≠ j → M i j = L i j + A i + B j) :
    localTest u M P r m = localTest u L P r m := by
  have box := tested_deg s hc hr hm
  have e : localTest u M P r m = localTest u L P r m +
      localTest u (fun i _ => A i) P r m + localTest u (fun _ j => B j) P r m := by
    simp only [localTest,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i=j
    · simp [h,tested,CharTwo.add_self_eq_zero]
    rw [clean i j h]; ring
  have x : localTest u (fun i _ => A i) P r m = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← mul_zero (lagrangeWeight u i * A i),← (box.last (u i) 0).sum hu hd,Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have y : localTest u (fun _ j => B j) P r m = 0 := by
    unfold localTest
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← mul_zero (lagrangeWeight u j * B j),← (box.first 0 (u j)).sum hu hd,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e,x,y,add_zero,add_zero]

def orderedEntry (T : Tournament (Fin n)) (i j : Fin n) : K := tourEntry (T.adj i j)

theorem local_detect {u : Fin (2*d) → K} (hu : Function.Injective u)
    {c : ℕ} {P : K → K → K} (s : Slice d c P) (T : Tournament (Fin (2*d)))
    (o : Equiv.Perm (Fin (2*d))) (ord : ∀ i j, T.adj (o i) (o j) = if i<j then 1 else 0)
    (z : ∀ r < d-c-1, ∀ m < d+c, localTest u (orderedEntry T) P r m = 0) : P = 0 := by
  rcases s with h|⟨h,Q,rfl,cap⟩
  · exact h
  have e : Q = 0 := by
    apply (rowTest_iff T u).mp (transitive_any_order (by omega) T hu o ord)
    apply row_zero_of_response
    intro p hp q hq
    rw [← z p (by omega) q (by omega)]
    simp only [localTest,tested,orderedEntry,response,lagWt_eq_lagrangeWeight,CharTwo.sub_eq_add]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp [e,funext_iff,evalBiv]

#print axioms local_detect
end
end Harborth.EvenScalar.Grid
