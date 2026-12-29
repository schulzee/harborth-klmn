import BundleAllChains

namespace Harborth.EvenStage.BundleAll
open Finset Polynomial OrderOne.Shift
noncomputable section
variable {K : Type} [Field K] {m n A B : ℕ}

def series (P : Fin m → K) (z : K) := ∑ i, P i * z ^ i.val

theorem interpolate {x : Fin n → K} (hx : Function.Injective x)
    (P : Fin m → K) (cap : ∀ i, A < i.val → P i = 0)
    (S : Finset (Fin n)) (size : A < S.card)
    (off : ∀ i ∈ S, series P (x i) = 0) : ∀ i, P i = 0 := by
  let Q : K[X] := ∑ i, C (P i) * X ^ i.val
  have deg : Q.natDegree ≤ A := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    by_cases h : A < i.val
    · simp [cap i h]
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow];omega)
  have z := Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero Q
    (hx.comp (Subtype.val_injective (p:=fun i => i ∈ S)))
    (fun i => by simpa only [Q,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,series,
      Function.comp_apply] using off i.val i.property) (by simp;omega)
  intro i
  have e := congrArg (fun q : K[X] => q.coeff i.val) z
  simpa [Q,finsetSum_coeff,coeff_C_mul,coeff_X_pow,← Fin.ext_iff] using e

def grid (P : Fin m → Fin m → K) (u v : K) := series (fun i => series (P i) v) u

lemma grid_swap (P : Fin m → Fin m → K) (u v : K) :
    grid P u v = grid (fun i j => P j i) v u := by
  simp only [grid,series,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma grid_one {x : Fin n → K} (hx : Function.Injective x)
    (P : Fin m → Fin m → K) (cap : ∀ i j, A < i.val → P i j = 0)
    (v : K) (S : Finset (Fin n)) (size : A < S.card)
    (off : ∀ i ∈ S, grid P (x i) v = 0) : ∀ i, series (P i) v = 0 :=
  interpolate hx _ (fun i h => sum_eq_zero fun j _ => by rw [cap i j h,zero_mul]) S size off

theorem triangular {x : Fin n → K} (hx : Function.Injective x)
    (P : Fin m → Fin m → K) (cap : ∀ i j, P i j ≠ 0 → i.val ≤ A ∧ j.val ≤ B)
    (S : Sides n) (size : A+B+3 ≤ S.size)
    (ord : ∀ i j, S.before i j → grid P (x i) (x j) = 0) : ∀ i j, P i j = 0 := by
  have fst (i j) (h : A < i.val) : P i j = 0 := by
    by_contra ne; exact h.not_ge (cap i j ne).1
  have snd (i j) (h : B < j.val) : P i j = 0 := by
    by_contra ne; exact h.not_ge (cap i j ne).2
  have size' : A+B+3 ≤ (univ : Finset (Fin n)).card := size.trans
    (by unfold Sides.size; rw [← card_union_of_disjoint S.dis];exact card_le_card (subset_univ _))
  have line : Lines (fun i j => grid P (x i) (x j) = 0) A B := by
    constructor
    · intro i U h z j
      have e := grid_one hx (fun i j => P j i) (fun i j => snd j i) (x i) U h
        (fun k hk => (grid_swap P _ _).symm.trans (z k hk))
      rw [grid_swap]
      unfold grid; rw [series]; exact sum_eq_zero fun k _ => by rw [e k,zero_mul]
    · intro j U h z i
      have e := grid_one hx P fst (x j) U h z
      unfold grid; rw [series]; exact sum_eq_zero fun k _ => by rw [e k,zero_mul]
  have all := two_chains line S size ord
  intro i
  exact interpolate hx (P i) (snd i) univ (by omega) fun j _ =>
    grid_one hx P fst (x j) univ (by omega) (fun k _ => all k j) i

#print axioms triangular
end
end Harborth.EvenStage.BundleAll
