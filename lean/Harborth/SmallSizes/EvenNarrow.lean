import Harborth.EvenGrid.Complete
import Harborth.SmallSizes.EvenStart

/-!
# Small sizes: tables with parts `2a`, `2` and `n`
The bound `H (2a) 2 n` for tables (`narrow_table`). There are no positive levels; one projection
fixes the central space. Paper: Section `sec:small`, Theorem `thm:first` for an even grid.
-/

/-! ### EvenReduction -/
section
namespace Harborth.EvenGrid.Grid
open Common Common.Ordered Common.Path Finset
noncomputable section
variable {a d : ℕ} {D : B1 a d} {J L : Slot a d}

open Module LinearMap Harborth.Detectors
set_option maxHeartbeats 500000

theorem gridPos (ha : 1 ≤ a) (hd : 1 ≤ d) (w : Witness D) :
    (twiceSigma D:ℤ) ≤ 2*excess D := by
  have h := w.size.trans (dim w)
  unfold twiceSigma excess
  rw [show sigma D 0 = 2 * finrank (K a d) (spaceA D 0) by
    unfold sigma; rw [← level_zero D (by omega),two_mul]]
  zify [show 1 ≤ a by omega, show 1 ≤ d by omega] at h
  push_cast
  linarith only [h]

end
end Harborth.EvenGrid.Grid

namespace Harborth.EvenGrid
open Harborth.Lists.Positive.Filtration Common Harborth.Formula Harborth.Straight
noncomputable section
variable {a d n : ℕ}

def CutInputsPos : Prop := ∀ {a d n : ℕ}, 1 ≤ a → 1 ≤ d → ∀ B : EvenGrid.Table a d n, ∀ b : Fin n,
  ∃ y : Fin n → K a d, Function.Injective y ∧
    let M := (merged (index a d) B).cells.block labels b
    ∀ l i, 1 ≤ i → i < n → dimA B y l i + dimB B y l i ≤
      D y (graphs M) i + D y (dualGraphs M) i + (dimA B y (l+1) i + dimB B y (l+1) i)

theorem table_gapPos (h : CutInputsPos) (ha : 1 ≤ a) (hd : 1 ≤ d)
    (B : EvenGrid.Table a d n) (b : Fin n) :
    2*excess (grid b B) - twiceSigma (grid b B) ≤
      2*((OddGrid.fullCount B:ℤ) - H (2*a) (2*d) n) := by
  let : Nonempty (T a d ⊕ T a d) := ⟨.inl (.inl ⟨0,by omega⟩)⟩
  let : Infinite (K a d) :=
    Infinite.of_injective _ (IsFractionRing.injective (MvPolynomial (T a d ⊕ T a d) F) (K a d))
  obtain ⟨y,hy,g⟩ := h ha hd B b
  have hx : AlgebraicIndependent F (labels (a:=a) (d:=d)) :=
    (independent_nodes a d).comp (fun i => .inr (index a d i))
      (Sum.inr_injective.comp (index a d).injective)
  have steps : Steps (grid b B) y ((merged (index a d) B).cells.block labels b)
      (dimA B y) (dimB B y) :=
    ⟨fun l => by rw [dimA,dimB,D_zero,D_zero,add_zero],
      evalA B b hy,evalB B b hy,g⟩
  rw [full_count B b]
  exact reduction _ _ b (by omega) hx hy steps (mixed_count B y hy b (Nat.div_le_self n 2))

end
end Harborth.EvenGrid

namespace Harborth.EvenGrid
open Common Finset Polynomial Harborth.Lists.Positive.Filtration TraceSystem Module
open Harborth.Formula Harborth.Straight
noncomputable section
variable {a d n t j : ℕ} (B : EvenGrid.Table a d n) (b : Fin n) (y : Fin n → K a d)

theorem cut_inputsPos : CutInputsPos := by
  intro a d n ha hd B b
  obtain ⟨y,hy,hg⟩ := outer_nodes n (show 2 ≤ a+d by omega)
  exact ⟨y,hy,fun _ _ _ ht => diagonal B b y (by omega) hy hg ht.le⟩

end
end Harborth.EvenGrid
end

/-! ### EvenNarrow -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common (B1 K)
open MvPolynomial
noncomputable section
variable {a : ℕ} {G : B1 a 1} {D : Poly a 1}

private def emptyTail (a : ℕ) : Tail a 1 where
  e := 0
  r := 0
  recurs := by simp
  finite := ⟨0,by simp⟩

private theorem emptyRegular : Regular G (emptyTail a) :=
  ⟨fun _ => Submodule.zero_mem _,by simp [emptyTail]⟩

private theorem emptyCenter (hc : D ∈ central a 1) :
    center (emptyTail a) D ∈ central a 1 := by
  simpa [center,emptyTail,rev] using hc

private theorem narrow_zero (hc : D ∈ central a 1) (h : Ready G (emptyTail a) D) :
    D = 0 := by
  have p : py 0 D = D := by
    clear h
    induction hc using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨x,y,s,t,k,rfl⟩ := hm
      rw [py,onMono_apply,show t = 0 by omega]
      simp
    | zero => exact map_zero _
    | add _ _ _ _ u v => rw [map_add,u,v]
    | smul _ _ _ u => rw [map_smul,u]
  exact p.symm.trans ((Division.term_zero h).symm.trans (Division.vanish h 0))

set_option maxHeartbeats 900000 in
theorem center_unique (ha : 1 ≤ a) {J : Common.Ordered.Slot a 1}
    (hj : J ∈ Grid.center G) (gone : Common.Ordered.Vanish G J)
    (di : ∀ i p, J i p i p = 0) : J = 0 := by
  obtain ⟨D,rfl,⟨hc,cap,edge⟩,_⟩ := central_table hj
  have v : Vanish G D := gone
  have hd := diag_of_gridPos ha le_rfl (span_mono (by unfold capA;intros;omega) cap) di
  have reg : Regular G (emptyTail a) := emptyRegular
  have e : D + (emptyTail a).r 0 ∈ edgeSpace G := by simpa [emptyTail] using edge
  have oth : rev D + (emptyTail a).r 0 ∈ span a 1 (fun _ _ s t => s<a ∧ t<1) := by
    rw [show (emptyTail a).r 0 = 0 from rfl,add_zero]
    exact span_rev hc (by intros;omega)
  have sym : rev D = D := by
    have c : D + rev D ∈ central a 1 :=
      Submodule.add_mem _ hc (span_rev hc (by intros;omega))
    have alt : diag (D + rev D) = 0 := by
      rw [diag,map_add,← diag,← diag,diag_rev,CharTwo.add_self_eq_zero]
    have start : Start G (emptyTail a) (D + rev D) :=
      start_idPos ha le_rfl (span_mono (by unfold capA;intros;omega) cap) v hd reg
        (by simp [emptyTail]) (edge_left e) (edge_right G oth)
    have z := narrow_zero c ⟨⟨reg,emptyCenter c,rev_twice D,vanish_sum_rev v⟩,alt,start⟩
    exact (CharTwo.add_eq_zero.mp z).symm
  have cap' : D ∈ span a 1 (capB a 1) := by
    rw [← sym]
    exact span_rev cap (by unfold capA capB; intros; omega)
  have bounds : D ∈ four a 1 (2*a-1) (2*1-1) (a+1-2) (a+1-2) :=
    span_mono (by unfold capA capB; intros; omega) (span_both cap cap')
  have rest := central_nonmaxPos ha le_rfl v sym bounds
    (fun _ _ _ _ => edge_zero e reg) (by intros; omega)
  obtain ⟨N,sum,nx,caps,orth⟩ := half_orth (Z:=0) sym hd bounds (emptyCenter hc)
    (Submodule.zero_mem _) (Submodule.zero_mem _) (by simp [emptyTail]) (by simp) rest
  have calcD := half_calcPos ha le_rfl hd v
    (span_mono (by unfold capA; intros; omega) cap) sum nx caps orth
  have start : Start G (emptyTail a) D := fun i hi g hg t ht y hy =>
    (calcD i hi.le g hg t ht y hy).trans (edge_left e i hi g hg t ht y hy)
  rw [narrow_zero hc ⟨⟨reg,emptyCenter hc,sym,v⟩,hd,start⟩,map_zero]

end
end Harborth.EvenGrid.Inject

namespace Harborth.EvenGrid
open Common Finset Formula
variable {a n : ℕ}

private theorem center_size {d : ℕ} (D : B1 a d) (ha : 1 ≤ a) (hd : 1 ≤ d)
    (small : min a d = 1) :
    a*(a-1)*d*(d-1) + Module.finrank (K a d) (spaceA D 0) +
    ∑ j ∈ Icc 1 (min a d-1), sigma D j ≤ Module.finrank (K a d) (Grid.center D) := by
  rw [small,show (1:ℕ)-1 = 0 by rfl,Icc_eq_empty_of_lt (by decide),sum_empty,add_zero]
  exact Grid.center_dim (D:=D) ha hd (Special.projections D ha hd 0)

private theorem center_test {d : ℕ} (D : B1 a d) (J L : Ordered.Slot a d) :
    Grid.target D (Ordered.wz a d * J * Ordered.rev L) = Grid.form D J L := by
  simp only [Grid.form, LinearMap.mk₂_apply]
  rfl

private theorem only_center {d : ℕ} (D : B1 a d) (ha : 1 ≤ a) (hd : 1 ≤ d)
    (small : min a d = 1)
    (unique : ∀ J ∈ Grid.center D, Ordered.Vanish D J → (∀ i p, J i p i p = 0) → J = 0) :
    (twiceSigma D : ℤ) ≤ 2 * excess D := by
  apply Grid.gridPos (D:=D) ha hd
  refine ⟨Grid.center D,Grid.center_support D,center_size D ha hd small,?_,unique⟩
  intro J h L g
  rw [center_test]
  exact Grid.center_tests h g

theorem narrow_grid (ha : 1 ≤ a) (D : B1 a 1) :
    (twiceSigma D : ℤ) ≤ 2 * excess D :=
  only_center D ha le_rfl (by omega) (fun _ h => Inject.center_unique ha h)

theorem narrow_table (ha : 1 ≤ a) (hn : 0 < n) (B : EvenGrid.Table a 1 n) :
    H (2*a) 2 n ≤ OddGrid.fullCount B := by
  let b : Fin n := ⟨0,hn⟩
  have h := table_gapPos cut_inputsPos ha le_rfl B b
  have k := narrow_grid ha (grid b B)
  change H (2*a) (2*1) n ≤ OddGrid.fullCount B
  omega

end Harborth.EvenGrid
end
