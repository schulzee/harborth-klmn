import Harborth.SmallSizes.OddReduction

/-!
# Small sizes: a part with one vertex
The bound for tables with parts `1`, `2h+1`, `2d` (`singleton_table`). The node of the part of
size one has no moment tests, and the second space is zero. Paper: Section `sec:small`.
-/

namespace Harborth.OddGrid.Mixed
open Harborth.EvenGrid.TraceSystem
open Finset Polynomial Harborth.Lists.Positive.Filtration
noncomputable section
variable {a d n t j l m : ℕ} (B : B1 a d n) (b : Fin n) (w : Fin n → K a d)

theorem backASingleton (_hj : j ≤ min a d) (ha : a = 0) (_hy : Function.Injective w)
    {f : PolyBox (a+1-j) (d-j) a d} (_hf : f ∈ space w (localA (RingHom.id _) B j) t)
    (i : Right (a+d+1) n t) (p : O a) :
    (OddGrid.Mixed.extend true x y (auxA B b w f i)).eval (x p) = backs B b w f i (x p) (.inl p) := by
  rw [atX true xin y (auxA B b w f i) (fun _ _ hl => by simp [ha,side] at hl)]
  unfold auxA backs
  rw [xi_sum B b w (fun q => (basis (!true) y q).eval (x p)) (.inl p) i.2.val i.1.val
    (fun q => corner w f p (fstHalf (!true) q))]
  simp_rw [faceA (!true) (by simp [side]) w f]

end
end Harborth.OddGrid.Mixed

namespace Harborth.OddGrid.Mixed
open Harborth.EvenGrid.TraceSystem
open Harborth.Common (A weight)
open Harborth.EvenGrid (recover)
open Finset Polynomial Harborth.Lists.Positive.Filtration
noncomputable section
variable {a d n t j l m : ℕ} (B : B1 a d n) (b : Fin n) (w : Fin n → K a d)

theorem pASingleton (hj : j ≤ min a d) (ha : a = 0) (hy : Function.Injective w) (ht : t ≤ n)
    {f : PolyBox (a+1-j) (d-j) a d} (hf : f ∈ space w (localA (RingHom.id _) B j) t)
    (r : A (a+d+1)) (p : O a) (hr : ix a d r = .inl p) :
    ev (nodes r) (LA B b w t f) ∈ LinearMap.ker (P (block B) labels w b t r).mulVecLin := by
  rw [mem_P]
  constructor
  · intro m
    simp only [ev_apply,LA,lift,Sum.elim_inl,labels,nodes,hr]
    apply front_zeros w hy ht (mem_space.mp hf).1 _ _ _ m
    intro c
    rw [show xy (.inl p) = x (h:=d) p from rfl,← faceA false (by simp [side]) w f]
    exact sum_eq_zero fun q _ => by
      rw [corner,vanA _ ((mem_space.mp hf).2 c).2,mul_zero]
  · intro i
    rw [LA,diff_eval B b w true (mem_space.mp hf).1,nodes,hr,
      show xy (.inl p) = x (h:=d) p from rfl, backASingleton B b w hj ha hy hf,CharTwo.add_self_eq_zero]

end
end Harborth.OddGrid.Mixed

namespace Harborth.OddGrid.Mixed
open Harborth.EvenGrid.TraceSystem
open Harborth.Common (A weight)
open Harborth.EvenGrid (recover)
open Finset Polynomial Harborth.Lists.Positive.Filtration Module
noncomputable section
variable {a d n t j l m : ℕ} (B : B1 a d n) (b : Fin n) (w : Fin n → K a d)

theorem qASingleton (hj : j ≤ min a d) (ha : a = 0) (hy : Function.Injective w) (ht : t ≤ n)
    {f : PolyBox (a+1-j) (d-j) a d} (hf : f ∈ space w (localA (RingHom.id _) B j) t) :
    LA B b w t f ∈ Qtarget B b w t := by
  refine mem_space.mpr ⟨lift_width true (by omega) f _,fun r => ?_⟩
  cases hr : ix a d r with
  | inl p => exact p_to_q B b w r (pASingleton B b w hj ha hy ht hf r p hr)
  | inr q =>
    rw [mem_Q]
    intro i
    rw [LA,diff_eval B b w true (mem_space.mp hf).1,diff_eval B b w true (mem_space.mp hf).1,
      labels,nodes,hr]
    exact backQ_B B b w hy hf i q

end
end Harborth.OddGrid.Mixed

namespace Harborth.OddPairs
open Harborth.OddGrid Harborth.OddGrid.Mixed
open Harborth.EvenGrid.TraceSystem
open Harborth.Formula Harborth.Lists.Positive.Filtration
open Finset Module
noncomputable section
variable {a h d n : ℕ}
set_option maxHeartbeats 1200000

set_option synthInstance.maxHeartbeats 100000 in
theorem singleton_diagonal (B : B1 a h n) (b : Fin n) (u : Fin n → K a h)
    (ha : a = 0) (hh : 1 ≤ h) (hu : Function.Injective u)
    (hg : ∀ i, u i ∈ ground Mixed.labels) (hd : d ≤ n) :
    total B u 0 d ≤ first B b u d := by
  have emp : IsEmpty (SideB a h 0) := ⟨fun x => by have := x.1.isLt; omega⟩
  have z : imB B u 0 d = ⊥ := LinearMap.range_eq_bot.mpr
    (LinearMap.ext fun x => by rw [Subsingleton.elim x 0,map_zero];rfl)
  have sub : imA B u 0 d ≤ (Qtarget B b u d).map (read u 0) := by
    rintro _ ⟨f,rfl⟩
    exact ⟨_,qASingleton B b u (Nat.zero_le _) ha hu hd f.property,
      read_lift (l:=a+1) (m:=h) (j:=0) u (by omega) true (mem_space.mp f.property).1 _⟩
  let : Module.Finite (K a h) (Qtarget B b u d) := by unfold Qtarget Qspace; infer_instance
  have q := (Submodule.finrank_mono sub).trans (Submodule.finrank_map_le _ _)
  have hl : Function.Injective (Mixed.labels (a:=a) (d:=h)) := lin.comp (ix a h).injective
  have r : (finrank (K a h) ↥(imA B u 0 d) : ℤ) ≤ first B b u d :=
    (Int.ofNat_le.mpr q).trans (beforeQ (cut B) Mixed.labels u b nodes hg
      (pair_independent a h) (show 2 ≤ a+h+1 by omega) hl hu hd)
  rw [count_pairs,z,sup_bot_eq]
  exact (add_le_of_nonpos_right (end_pairs B u hu hd (by omega))).trans r

/-- At half-size zero, the first list entry pays the entire initial dimension. -/
theorem singleton_table (B : B1 a h (2*d)) (ha : a = 0) (hh : 1 ≤ h) (hd : 1 ≤ d) :
    H (2*a+1) (2*h+1) (2*d) ≤ fullCount B := by
  obtain ⟨u,hu,hg⟩ := outer_nodes (a:=a) (d:=h) (2*d) (by omega)
  let b : Fin (2*d) := ⟨0,by omega⟩
  let : Infinite (K a h) := Infinite.of_injective _
    (IsFractionRing.injective (MvPolynomial (T a h ⊕ T a h) Common.F) (K a h))
  have init := initial (RingHom.id _) B u hu b
  change tau a h (2*d) ≤ EvenGrid.mix B (ix a h) + total B u 0 d at init
  have diag := singleton_diagonal B b u ha hh hu hg (show d ≤ 2*d by omega)
  let M := (cut B).cells.block Mixed.labels b
  let c := EvenGrid.cost (2*d) (w (D u (EvenGrid.graphs M)))
  have one : c 0 = second B b u d + first B b u d := by
    unfold c
    rw [EvenGrid.list_cost u M hu (by omega),show 2*d/2=d by omega,Nat.sub_zero]
    rfl
  have le : c 0 ≤ ∑ i ∈ range d, c i :=
    single_le_sum (f:=c) (fun i _ => EvenGrid.cost_nonneg _ i
      (weight_nonneg u (EvenGrid.graphs M))) (mem_range.mpr hd)
  have list := list_sumPos B b u (by omega) hu
  change (∑ i ∈ range d, c i) - second B b u d ≤ _ at list
  have surplus : (z (2*OddGrid.k a h) : ℤ)*z (2*d) + tau a h (2*d) ≤
      (cut B).count + EvenGrid.mix B (ix a h) := by omega
  change H (2*a+1) (2*h+1) (2*d) ≤ OddGrid.total B
  apply Int.ofNat_le.mp
  rw [full_count,split_H]
  have baseline : (a:ℤ)^2*h^2 = 0 := by simp [ha]
  rw [baseline]
  omega

end
end Harborth.OddPairs
