import FourColumnBoundaryScale

namespace Harborth.BasePaper.Spoke.Four
open Harborth.BasePaper.Spoke.NoPole Harborth.BasePaper.Pencil Harborth.ParallelSmallOdd
open Harborth.Paper1 Harborth.FourColumn Polynomial Finset
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {a n : ℕ}

open Coupled
variable {h : ℕ} (G : Grid K (2*a+1) 4) (D : TripArc.Stars (2*a+1) 4 (2*h+1))
  (U : I a h → I a h → K)

def gridTable (e b f : ℕ) (y x : Pt (2*a+1)) :=
  G.base x.1 x.2 * G.s x.1 ^ e * G.base y.1 y.2 * G.t y.2 ^ b * G.s y.1 ^ f *
  gridVal U (G.t x.2) (G.s x.1) (G.t y.2) (G.s y.1)

def bdSlot (p : I a h) (b f : ℕ) (x : Pt (2*a+1)) := coupled G p b f 0 x.1 x.2

lemma table_sum (e b f : ℕ) :
    gridTable G U e b f = ∑ p, ∑ q, U p q •
      (fun y x => bdSlot G p 0 e x * bdSlot G q b f y) := by
  funext y x
  simp only [gridTable,gridVal,mul_sum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  simp only [bdSlot,coupled,pow_zero,div_one]
  ring

variable [CharP K 2] (ht : ∀ i, G.t i ≠ 0)
include ht

set_option maxHeartbeats 400000 in
lemma slot_marg (p : I a h) (b f : ℕ) (hb : b < 2) (hf : f ≤ a) (hp : h < p.k) :
    marg (bdSlot G p b f) = 0 := by
  funext v
  cases v with
  | inl i => simp only [marg,bdSlot,Pi.zero_apply]; exact coupled_row (d:=2) (a:=a) (h:=h) G p b f 0 (by omega) (by omega) (by omega) ht i
  | inr j => simp only [marg,bdSlot,Pi.zero_apply]; exact coupled_col (d:=2) (a:=a) (h:=h) G p b f 0 (by omega) (by omega) (by omega) ht j

lemma low_slot (p : I a h) (hp : p.k ≤ h) (e : ℕ) (x : Pt (2*a+1)) :
    bdSlot G p 0 e x = G.base x.1 x.2 *
      (G.t x.2 ^ (0 + min p.j 2) * G.s x.1 ^ (e+(p.j-2))) *
      (G.t x.2/(G.t x.2+G.s x.1))^(h-0-p.k) := by
  let t := G.t x.2
  let s := G.s x.1
  have hn := ht x.2
  have nz := sum_ne (d:=2) G x.1 x.2
  have id : gg p t s = t^(min p.j 2) * s^(p.j-2) * (t/(t+s))^(h-p.k) := by
    have tn : t ≠ 0 := hn
    have sn : t+s ≠ 0 := nz
    unfold gg
    rw [show s/t+1 = (t+s)/t by field_simp; ring]
    nth_rw 1 [show p.j = min p.j 2 + (p.j-2) by omega]
    rw [show ((t+s)/t)^h = ((t+s)/t)^(h-p.k) * ((t+s)/t)^p.k by rw [← pow_add,Nat.sub_add_cancel hp]]
    simp only [pow_add,div_pow]
    field_simp
  dsimp [t,s] at id
  simp only [bdSlot,coupled,id,pow_zero,one_mul,div_one,Nat.sub_zero,zero_add,pow_add]
  ring

theorem fill_grid (sup : Supported U) (ho : GridOnly G D U 1) (i k) (e b f : ℕ)
    (he : e < a) (hb : b ≤ 1) (hf : f < a) :
    flow (ribbon D K) i k (takeMarg K _ (gridTable G U e b f)) = 0 := by
  rw [← ho 0 0 e b f (by omega) (by omega) (by omega) (by omega) (by omega),table_sum]
  simp only [map_sum,map_smul,take_pair,flow_pair,smul_eq_mul]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  by_cases z : U p q = 0
  · simp [z]
  by_cases h : p.k ≤ h
  · have hq := sup p q z
    simp only [ribbon,Prod.mk.eta]
    rw [if_pos (by omega),← tree D i k (bdSlot G p 0 e) (bdSlot G q b f) (slot_marg G ht q b f (by omega) (by omega) (by omega))]
    simp_rw [low_slot G ht p h]
    rfl
  · rw [if_neg (by omega),slot_marg G ht p 0 e (by omega) (by omega) (by omega)]
    simp

#print axioms fill_grid
end
end Harborth.BasePaper.Spoke.Four
