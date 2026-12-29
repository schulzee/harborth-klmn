import TwoEven47Charges

/-! #257 Theorem 15. The last cheapest stage can only move forward
as the row increases. Absorb the entire vertical price of a stage into
its potential to telescope an optimal path, including both endpoints. -/
namespace Harborth.ThreeOdd47.Path
open Finset
variable (J d : ℕ) (charge height b : ℕ → ℕ → ℤ)

def potential (s k : ℕ) : ℤ := b s k + ∑ t ∈ Ico s d, height t k
def fare (s k : ℕ) : ℤ := charge s k + height s k

structure Moves : Prop where
  top : ∀ k ≤ J, b d k = 0
  base : ∀ s < d, height s 0 = 0
  eval : ∀ s < d, ∀ k ≤ J, b s k ≤ charge s k + b (s+1) k
  step : ∀ s < d, ∀ k < J, b s k ≤ b s (k+1) +
      ∑ t ∈ Ico s d, (height t (k+1) - height t k)
  ordered : ∀ s < d, ∀ k < J, fare charge height (s+1) (k+1) - fare charge height (s+1) k ≤
      fare charge height s (k+1) - fare charge height s k

def Last (s k : ℕ) := k ≤ J ∧ ∀ j ≤ J, fare charge height s k ≤ fare charge height s j ∧
    (fare charge height s k = fare charge height s j → j ≤ k)

theorem exists_last (s : ℕ) : ∃ k, Last J charge height s k := by
  let u := range (J+1)
  have z : 0 ∈ u := mem_range.mpr (by omega)
  obtain ⟨r,hr,h⟩ := exists_min_image u (fare charge height s) ⟨0,z⟩
  let V := u.filter fun j => fare charge height s r = fare charge height s j
  have ne : V.Nonempty := ⟨r,mem_filter.mpr ⟨hr,rfl⟩⟩
  obtain ⟨hk,e⟩ := mem_filter.mp (max'_mem V ne)
  refine ⟨V.max' ne,Nat.le_of_lt_succ (mem_range.mp hk),fun j hj => ?_⟩
  have hj' : j ∈ u := mem_range.mpr (by omega)
  exact ⟨e ▸ h j hj',fun he => le_max' V _ (mem_filter.mpr ⟨hj',e.trans he⟩)⟩

variable {J d charge height b}
theorem mono (h : Moves J d charge height b) {s i j : ℕ} (hs : s < d)
    (hi : Last J charge height s i) (hj : Last J charge height (s+1) j) : i ≤ j := by
  by_contra! e
  have cmp (k : ℕ) (jk : j ≤ k) (ki : k ≤ i) :
      fare charge height (s+1) k - fare charge height (s+1) j ≤
      fare charge height s k - fare charge height s j := by
    induction k, jk using Nat.le_induction with
    | base => simp
    | succ k _ ih =>
      have next := h.ordered s hs k (by have := hi.1; omega)
      linarith only [next,ih (by omega)]
  have a := (hi.2 j hj.1).1
  obtain ⟨y,p⟩ := hj.2 i hi.1
  exact e.not_ge (p (by linarith only [cmp i e.le le_rfl,a,y]))

theorem rise (h : Moves J d charge height b) {s i j : ℕ} (hs : s < d) (ij : i ≤ j) (hj : j ≤ J) :
    potential d height b s i ≤ potential d height b s j := by
  induction j, ij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    refine (ih (by omega)).trans ?_
    have m := h.step s hs j hj
    rw [sum_sub_distrib] at m
    unfold potential
    omega

theorem optimize (h : Moves J d charge height b) (hd : 0 < d) :
    ∃ C : ℕ → ℤ, b 0 0 ≤ ∑ s ∈ range d, C s ∧
      ∀ s < d, ∀ j ≤ J, C s ≤ fare charge height s j := by
  choose f hf using exists_last J charge height
  let p := fun s => potential d height b s (f s)
  have start : b 0 0 ≤ p 0 := by
    have z := rise h hd (Nat.zero_le _) (hf 0).1
    have u : potential d height b 0 0 = b 0 0 := by
      rw [potential,sum_eq_zero (fun t ht => h.base t (mem_Ico.mp ht).2),add_zero]
    exact u ▸ z
  have finish : p d = 0 := by simp [p,potential,h.top (f d) (hf d).1]
  have step (s : ℕ) (hs : s ∈ range d) :
      p s - p (s+1) ≤ fare charge height s (f s) := by
    rw [mem_range] at hs
    have m : potential d height b (s+1) (f s) ≤ p (s+1) := by
      by_cases lt : s+1 < d
      · exact rise h lt (mono h hs (hf s) (hf (s+1))) (hf (s+1)).1
      rw [show s+1=d by omega,finish]
      simp [potential,h.top (f s) (hf s).1]
    have a := h.eval s hs (f s) (hf s).1
    change potential d height b s (f s) - _ ≤ _
    unfold potential at m ⊢
    rw [sum_eq_sum_Ico_succ_bot hs (fun t => height t (f s))]
    unfold fare
    omega
  refine ⟨fun s => fare charge height s (f s),?_,fun s _ j hj => ((hf s).2 j hj).1⟩
  have z := sum_le_sum step
  rw [sum_range_sub',finish,sub_zero] at z
  exact start.trans z

#print axioms optimize
end Harborth.ThreeOdd47.Path
