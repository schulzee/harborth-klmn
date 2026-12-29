import TwoOdd47Diagonal
import TwoEven47Eval

/-! R98 Proposition 4.7. First diagonal, one evaluation, then second diagonal. -/
namespace Harborth.TwoOdd47
open Harborth.ThreeOdd47 Harborth.ThreeOdd47.Mixed
open Harborth.TwoEven47.TraceSystem
open Finset Module Harborth.EvenStage.Positive.Filtration
noncomputable section
variable {a h n i t j : ℕ} (B : B1 a h n) (b : Fin n) (u : Fin n → K a h)
set_option maxHeartbeats 1000000

theorem total_zero (hj : min a h < j) (t : ℕ) : total B u j t = 0 := by
  have ha : IsEmpty (SideA a h j) := ⟨fun x => by
    have hx := x.1.isLt
    have hy := x.2.1.isLt
    omega⟩
  have hb : IsEmpty (SideB a h j) := ⟨fun x => by
    have hx := x.1.isLt
    have hy := x.2.1.isLt
    omega⟩
  simp only [total,D,finrank_zero_of_subsingleton,Nat.cast_zero,zero_add]

theorem end_pairs (hu : Function.Injective u) (ht : t ≤ n) (hj : j = min a h) :
    D u (pairs B j) t ≤ 0 := by
  have e : imA B u j t ⊓ imB B u j t = ⊥ := by
    rcases le_total a h with l|l
    · have emp : IsEmpty (SideB a h j) := ⟨fun x => by
        have := x.1.isLt
        omega⟩
      have z : imB B u j t = ⊥ := LinearMap.range_eq_bot.mpr
        (LinearMap.ext fun x => by rw [Subsingleton.elim x 0,map_zero];rfl)
      rw [z,inf_bot_eq]
    have emp : IsEmpty (SideA a h j) := ⟨fun x => by
      have := x.2.1.isLt
      omega⟩
    have z : imA B u j t = ⊥ := LinearMap.range_eq_bot.mpr
      (LinearMap.ext fun x => by rw [Subsingleton.elim x 0,map_zero];rfl)
    rw [z,bot_inf_eq]
  have r := rest (j:=j) B u hu ht
  rw [count_pairs,e,finrank_bot,Nat.cast_zero,total_zero B u (by omega)] at r
  omega

def fee (j : ℕ) := if j < min a h then s B j else 0

theorem move [Infinite (K a h)] (ha : 2 ≤ a) (hh : 2 ≤ h) (hu : Function.Injective u)
    (hg : ∀ i, u i ∈ ground Mixed.labels) (ht : t < n) (j : ℕ) :
    total B u j (t+1) ≤ fee B j + first B b u (t+1) + second B b u t + total B u (j+1) t := by
  have nn : 0 ≤ second B b u t := Int.natCast_nonneg _
  rcases lt_trichotomy j (min a h) with l|l|l
  · have p := (bounds B b u ha hh hu hg l.le (show t+1 ≤ n from ht)).1
    have q := (bounds B b u ha hh hu hg l.le ht.le).2
    have r : D u (pairs B j) (t+1) ≤ s B j + D u (pairs B j) t :=
      TwoEven47.eval_step hu _ _ (fun c => le_iSup (pairs B j) c) ht
    rw [fee,if_pos l]
    omega
  · have p := (bounds B b u ha hh hu hg l.le (show t+1 ≤ n from ht)).1
    have q := end_pairs B u hu (show t+1 ≤ n from ht) l
    rw [fee,if_neg (by omega),total_zero (j:=j+1) B u (by omega)]
    omega
  · have np : 0 ≤ first B b u (t+1) := Int.natCast_nonneg _
    rw [fee,if_neg (by omega),total_zero B u l,total_zero B u (by omega)]
    omega


variable {d : ℕ} (B : B1 a h (2*d)) (b : Fin (2*d)) (u : Fin (2*d) → K a h)

theorem path [Infinite (K a h)] (ha : 2 ≤ a) (hh : 2 ≤ h) (hu : Function.Injective u)
    (hg : ∀ i, u i ∈ ground Mixed.labels) :
    total B u 0 d ≤ (∑ j ∈ range d, fee B j) +
      (∑ j ∈ range d, TwoEven47.cost (2*d)
        (w (D u (TwoEven47.graphs ((cut B).cells.block Mixed.labels b)))) j) - second B b u d := by
  let p (j : ℕ) := total B u j (d-j) + second B b u (d-j)
  have step (j : ℕ) (hj : j ∈ range d) : p j - p (j+1) ≤ fee B j + TwoEven47.cost (2*d)
      (w (D u (TwoEven47.graphs ((cut B).cells.block Mixed.labels b)))) j := by
    rw [mem_range] at hj
    have m := move B b u ha hh hu hg (t:=d-(j+1)) (by omega) j
    rw [show d-(j+1)+1=d-j by omega] at m
    rw [TwoEven47.list_cost u _ hu (by omega),show 2*d/2=d by omega]
    change _ ≤ fee B j + (second B b u (d-j) + first B b u (d-j))
    unfold p
    omega
  have h := sum_le_sum step
  rw [sum_range_sub',sum_add_distrib] at h
  have pz : p d = 0 := by simp only [p,tsub_self,total,second,D_zero,add_zero]
  rw [pz,sub_zero] at h
  exact (le_sub_iff_add_le).mpr h

#print axioms path

end
end Harborth.TwoOdd47
