import PencilStarRankBasis
namespace Harborth.BasePaper.Pencil.Star
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1500000
variable {K I : Type} [Field K] [Fintype I] {p q : ℕ}

namespace Data
variable (A : Data K I p q)

def dist (r i : I) : ℕ :=
  if A.idx i < A.idx r then p+q-(A.idx r).val+(A.idx i).val else (A.idx i).val-(A.idx r).val
def shift (r : I) (k : ℕ) : I :=
  A.idx.symm ⟨if (A.idx r).val+k < p+q then (A.idx r).val+k else ((A.idx r).val+k)%(p+q),
    by split; assumption; exact Nat.mod_lt _ (by have := (A.idx r).isLt; omega)⟩

lemma dist_lt (r i : I) : A.dist r i < p+q := by
  unfold dist; split <;> omega
@[simp] lemma dist_self (r : I) : A.dist r r = 0 := by simp [dist]

lemma dist_shift (r : I) {k : ℕ} (hk : k < p+q) : A.dist r (A.shift r k) = k := by
  simp only [dist,shift,Equiv.apply_symm_apply,Fin.lt_def]
  split_ifs <;> try omega
  all_goals
    have e : ((A.idx r).val+k)%(p+q) = (A.idx r).val+k-(p+q) := by
      rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
    omega

lemma dist_inj (r : I) : Function.Injective (A.dist r) := by
  intro i j e
  apply A.idx.injective
  apply Fin.ext
  unfold dist at e
  split_ifs at e <;> omega

lemma dist_zero (r i : I) : A.dist r i = 0 ↔ i = r :=
  by rw [← A.dist_self r,(A.dist_inj r).eq_iff]

lemma dist_sub {r i j : I} (h : A.dist r i < A.dist r j) :
    A.dist i j = A.dist r j - A.dist r i := by
  unfold dist at *
  split_ifs at * <;> omega

lemma shift_twice (eq : p = q) (r : I) : A.shift (A.shift r q) q = r := by
  have hp : 0 < p := by have := (A.idx r).isLt; omega
  have h := A.dist_shift r (k:=q) (by omega)
  apply A.dist_inj (A.shift r q)
  rw [A.dist_shift _ (by omega)]
  generalize A.shift r q = i at *
  unfold dist at *
  split_ifs at * <;> omega

lemma card_band (r : I) (P : ℕ → Prop) [DecidablePred P] (s : Finset ℕ)
    (sub : ∀ k, k < p+q → P k → k ∈ s) :
    (univ.filter fun i => P (A.dist r i)).card ≤ s.card :=
  card_le_card_of_injOn (A.dist r)
    (fun i hi => sub _ (A.dist_lt r i) (mem_filter.mp hi).2) (A.dist_inj r).injOn

lemma window (hp : 0 < p) (r : I) :
    ∃ f : Fin p → K, ∀ i, A.test f i = 0 ↔ q < A.dist r i := by
  have c := A.card_band r (fun k => q < k) (Ico (q+1) (p+q))
    (by intro k hk h; rw [mem_Ico]; omega)
  rw [Nat.card_Ico] at c
  obtain ⟨f,hf⟩ := roots A.inj (c.trans_lt (show p+q-(q+1) < p by omega))
  exact ⟨f,fun i => by simp [test,A.ne,hf]⟩

end Data
end
end Harborth.BasePaper.Pencil.Star
