import PencilTransport
import SpokeBalanceTree
import PencilProbe
import EvenStageExchange

/-! The grid restriction of a regular three-part star drawing. -/
namespace Harborth.BasePaper.Spoke
open Harborth.Upper Harborth.EvenStage Harborth.BasePaper.Pencil Harborth.Ribbon
noncomputable section
variable {l m n : ℕ} {K : Type} [Field K] (D : TripArc.Stars l m n)

def gridBits (r : Fin l) (i : Fin m) (t : Fin l) (j : Fin m) : Bool :=
  decide (D.matrix (ZMod 2) (.inl (r,i)) (.inl (t,j)) = 1)

def evenData (s : Fin l → K) (u : Fin m → K) (hs : Function.Injective s)
    (hu : Function.Injective u) : EvenStage.Data K l m :=
  ⟨s,u,hs,hu,gridBits D,0⟩

def gridRibbon (K : Type) [Field K] : Pairing K l m :=
  fun r i t j => D.matrix K (.inl (r,i)) (.inl (t,j))

theorem gridBits_meets (r i t j) (h : gridBits D r i t j = true) :
    Pencil.Meets D (.inl (r,i)) (.inl (t,j)) := by
  have e := of_decide_eq_true h
  by_cases sep : Separate (n:=n) (.inl (r,i)) (.inl (t,j))
  · right
    rw [D.matrix_free sep] at e
    intro z; rw [z,Nat.cast_zero] at e
    exact zero_ne_one e
  exact .inl sep

theorem gridBits_matrix : binary (gridBits D) = gridRibbon D (ZMod 2) := by
  funext r i t j
  simp only [binary,gridBits,gridRibbon,decide_eq_true_eq]
  generalize D.matrix (ZMod 2) (.inl (r,i)) (.inl (t,j)) = b
  rcases (show ∀ b : ZMod 2, b = 0 ∨ b = 1 by decide) b with rfl|rfl <;> simp

open scoped Classical in
theorem matrix_change (φ : ZMod 2 →+* K) (e f : Edge l m n) :
    φ (D.matrix (ZMod 2) e f) = D.matrix K e f := by
  simp only [TripArc.Stars.matrix,interaction,Segment.score,Segment.above,Segment.below,
    map_list_sum,List.map_map,Function.comp_def,map_add,apply_ite φ,map_one,map_zero]

variable [CharP K 2]

theorem evenData_matrix (s : Fin l → K) (u : Fin m → K) (hs : Function.Injective s)
    (hu : Function.Injective u) (r i t j) :
    (evenData D s u hs hu).matrix r i t j = D.matrix K (.inl (r,i)) (.inl (t,j)) := by
  let inst := ZMod.algebra K 2
  rw [← matrix_change D (algebraMap (ZMod 2) K)]
  change _ = algebraMap (ZMod 2) K (gridRibbon D (ZMod 2) r i t j)
  rw [← gridBits_matrix]
  cases bit : gridBits D r i t j <;> simp [EvenStage.Data.matrix,evenData,binary,bit]

private theorem common {v : V l m n} {e f : Edge l m n}
    (he : incident v e) (hf : incident v f) (ne : e ≠ f) :
    D.matrix K e f + D.matrix K f e = 1 := by
  obtain ⟨ie,ce⟩ := other_incident he
  obtain ⟨jf,cf⟩ := other_incident hf
  have diff : other v e ≠ other v f := by
    intro eq
    rw [← eq] at jf
    exact ne (unique_edge he hf ie jf (fun eq => ce (congrArg color eq)))
  rw [star_order D he hf ne,star_order D hf he ne.symm]
  rcases lt_or_gt_of_ne (D.distinct _ _ _ ce cf diff) with h|h
  · simp [h,h.not_gt]
  · simp [h,h.not_gt]

theorem gridRibbon_adjacency : Adjacency (gridRibbon D K) := by
  intro p i q j
  rw [CharTwo.sub_eq_add]
  unfold gridRibbon
  by_cases r : p = q
  · subst q
    by_cases t : i = j
    · subst j; simp [CharTwo.add_self_eq_zero]
    simpa only [if_true,if_pos rfl,if_neg t,add_zero] using
      (common (K:=K) D (v:=.inl p) (e:=.inl (p,i)) (f:=.inl (p,j))
        (.inl rfl) (.inl rfl) (by simp [t]))
  by_cases t : i = j
  · subst j
    simpa only [if_true,if_pos rfl,if_neg r,zero_add] using
      (common (K:=K) D (v:=.inr (.inl i)) (e:=.inl (p,i)) (f:=.inl (q,i))
        (.inr rfl) (.inr rfl) (by simp [r]))
  rw [D.matrix_free (by simp [Separate,ends,r,t]),D.matrix_free (by simp [Separate,ends,Ne.symm r,Ne.symm t]),
    D.wt_symm,CharTwo.add_self_eq_zero,if_neg r,if_neg t,add_zero]

theorem gridRibbon_orthogonal : orthogonal (gridRibbon D K) := by
  intro A B ha hb
  have marg0 (f : EdgeVec K l m) (hc : cyclic f) : marg (Function.uncurry f) = 0 := by
    funext u
    cases u with
    | inl r => exact hc.1 r
    | inr i => exact hc.2 i
  have eq := grid_pair D _ _ (marg0 A ha) (marg0 B hb)
  simp only [Fintype.sum_prod_type,Function.uncurry] at eq
  refine Eq.trans ?_ eq
  simp only [bil,Finset.mul_sum,gridRibbon]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring


theorem gridBits_adjacency : Adjacency (binary (gridBits D)) := by
  rw [gridBits_matrix]
  exact gridRibbon_adjacency D

theorem gridBits_orthogonal : orthogonal (binary (gridBits D)) := by
  rw [gridBits_matrix]
  exact gridRibbon_orthogonal D

theorem evenData_adj (s : Fin l → K) (u : Fin m → K)
    (hs : Function.Injective s) (hu : Function.Injective u) :
    Adjacency (evenData D s u hs hu).matrix := by
  rw [show (evenData D s u hs hu).matrix = gridRibbon D K by
    funext r i t j; exact evenData_matrix D s u hs hu r i t j]
  exact gridRibbon_adjacency D

theorem evenData_orthogonal (s : Fin l → K) (u : Fin m → K)
    (hs : Function.Injective s) (hu : Function.Injective u) :
    orthogonal (evenData D s u hs hu).matrix := by
  rw [show (evenData D s u hs hu).matrix = gridRibbon D K by
    funext r i t j; exact evenData_matrix D s u hs hu r i t j]
  exact gridRibbon_orthogonal D

#print axioms gridBits_adjacency
#print axioms gridBits_orthogonal
#print axioms evenData_matrix
end
end Harborth.BasePaper.Spoke
