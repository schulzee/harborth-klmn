import PencilStarRankEndpoints
namespace Harborth.BasePaper.Pencil.Star
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1500000
variable {K I : Type} [Field K] [Fintype I] {p q : ℕ}

namespace Data
variable (A : Data K I p q)

lemma recover (hq : 0 < q) (u : Fin q → K)
    (hu : ∀ i, ∑ j, u j * A.x i ^ j.val = 0) (j : Fin q) : u j = 0 := by
  have card := Fintype.card_congr A.idx
  rw [Fintype.card_fin] at card
  have e := series_zero u Fin.val A.x A.inj (by omega)
    (fun i => by omega) hu
  have t := congrArg (fun P : Polynomial K => P.coeff j.val) e
  simpa [series_coeff,Fin.val_inj] using t

lemma faithful (hq : 0 < q) (z : Tensor K q) (hz : ∀ i j, A.entry z i j = 0) : z = 0 := by
  have part (s : Fin q) (j : I) : (∑ t, z s t * A.x j ^ t.val) = 0 := by
    apply A.recover hq (fun s => ∑ t, z s t * A.x j ^ t.val) _ s
    intro i
    rw [← hz i j]
    simp only [entry,value,pairing,powers,sum_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  ext s t
  exact A.recover hq (z s) (part s) t

variable [CharP K 2]

lemma nearby (hp : 0 < p) (hpq : q ≤ p+1) (z : Tensor K q) (hz : A.Kernel z)
    (diag : ∀ i, A.entry z i i = 0) :
    ∀ d, ∀ r j, A.dist r j = d → A.sym z r j = 0 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro r j e
    by_cases same : r = j
    · subst j; simp [sym,diag]
    have pos : 0 < A.dist r j := Nat.pos_of_ne_zero (mt (A.dist_zero r j).mp (Ne.symm same))
    obtain ⟨f,hf⟩ := A.window hp r
    have a := A.zeroH hpq z hz diag hf j
    unfold H at a
    rw [sum_eq_single_of_mem r (mem_univ _)] at a
    · rw [folded,if_neg same,A.dist_self,if_pos pos] at a
      exact (mul_eq_zero.mp a).resolve_left (by simp [hf])
    · intro i _ ne
      have pi : 0 < A.dist r i := Nat.pos_of_ne_zero (mt (A.dist_zero r i).mp ne)
      unfold folded
      split_ifs with y t
      · rw [diag,mul_zero]
      · rw [ih (A.dist i j) (by rw [A.dist_sub t]; omega) i j rfl,mul_zero]
      · rw [mul_zero]

theorem symmetric (hp : 0 < p) (hq : 0 < q) (hpq : q ≤ p+1) (z : Tensor K q)
    (hz : A.Kernel z) (diag : ∀ i, A.entry z i i = 0) : z.transpose = z := by
  have eq : z + z.transpose = 0 := by
    apply A.faithful hq
    intro i j
    simp only [entry,value,pair_add,pair_swap]
    exact A.nearby hp hpq z hz diag _ i j rfl
  ext i j
  exact (CharTwo.add_eq_zero.mp (congrFun (congrFun eq i) j : z i j + z.transpose i j = 0)).symm

end Data
end
end Harborth.BasePaper.Pencil.Star
