import NineAffineReference
import NineAcross
import TenDiscGauge
namespace Harborth.EvenStage.Nine
open Finset Harborth.EvenStage.Ten Harborth.EvenStage.Ten.Discrepancy
noncomputable section
open scoped Classical
variable {K : Type} [Field K] [CharP K 2] [Algebra (ZMod 2) K] [Infinite K]
set_option maxHeartbeats 1600000

omit [Infinite K] in
lemma supported (x : Ix → K) (ind : AlgebraicIndependent (ZMod 2) x)
    (δ : ℕ) (cap : δ ≤ 2) (M : Mask) (w : Fin 2 → K) (ker : Kernel x M ∅ δ w) :
    ∃ a b : Ix → Bool, ∀ i j, i ≠ j → Discrepancy.root (x i) w ≠ 0 →
      M i j = (a i ^^ b j) := by
  by_cases h : w = 0
  · exact ⟨fun _ => false,fun _ => false,fun i _ _ nz => False.elim (nz (by simp [Discrepancy.root,h]))⟩
  obtain ⟨i,g⟩ := Affine.row_gauge ind w h ker
  obtain ⟨a,b,e⟩ := kernel_root x ind M ∅ (by simp) δ w (by omega) ker {i} (by simp) g
  refine ⟨a,b,fun k j kj nz => e k j kj ?_ (notMem_empty _)⟩
  intro mem
  exact nz ((Affine.eval_eq w _).symm.trans (mem_filter.mp mem).2)

omit [Infinite K] [Algebra (ZMod 2) K] in
lemma split_bit (a b c d : Bool) (e : (a ^^ b) = (c ^^ d)) :
    (if a then (1:K) else 0) =
      (if b then 1 else 0) + (if c then 1 else 0) + (if d then 1 else 0) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all [CharTwo.add_self_eq_zero]

theorem affine_output (D : Data K 9 10) (r : Row) (t : Col) (δ : ℕ) (cap : δ ≤ 2)
    (Q : Fin 2 → Fin 3 → K) (F : Subfield K) (hx : ∀ i, D.x i ∈ F)
    (hs : AlgebraicIndependent F D.u) (ind : AlgebraicIndependent (ZMod 2) D.x)
    (aux : Aux D r t (fun s v => s^δ * value Q s v)) :
    AffineGauge D r t (co Q) := by
  by_cases hz : co Q = 0
  · refine ⟨0,0,0,fun p j _ _ ne => ?_⟩
    exact False.elim (ne (by simp [hz,Discrepancy.root,atCol]))
  obtain ⟨L,e⟩ := across D r t δ Q aux
  obtain ⟨b,hb⟩ := Affine.reference ind cap F hx D.u hs (slices D r t) (co Q) hz L e
  choose A B h using fun j => supported D.x ind δ cap _ _ (hb j)
  refine ⟨fun p q => if hmask D r t p b q then 1 else 0,
    fun p j => if A j p then 1 else 0,fun q j => if B j q then 1 else 0,?_⟩
  exact fun p j q ne nz => split_bit _ _ _ _ (h j p q ne nz)

#print axioms affine_output
end
end Harborth.EvenStage.Nine
