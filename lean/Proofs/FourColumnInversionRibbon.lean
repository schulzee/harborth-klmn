import FourColumnBoundaryScale
import FourColumnDescent
import SpokeBalanceTree
import SpokeNoPoleStar

namespace Harborth.BasePaper.Spoke.Four
open Harborth.Upper Harborth.EvenStage Harborth.BasePaper.Pencil
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {l n : ℕ} (D : TripArc.Stars l 4 n)

private theorem common {v : V l 4 n} {e f : Edge l 4 n}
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

theorem ribbon_adj : Adjacency (ribbon D K) := by
  intro p i q j
  rw [CharTwo.sub_eq_add]
  unfold ribbon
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

theorem ribbon_orthogonal : orthogonal (ribbon D K) := by
  intro A B ha hb
  have marg0 (f : EdgeVec K l 4) (hc : cyclic f) : marg (Function.uncurry f) = 0 := by
    funext u
    cases u with
    | inl r => exact hc.1 r
    | inr i => exact hc.2 i
  have eq := grid_pair D _ _ (marg0 A ha) (marg0 B hb)
  simp only [Fintype.sum_prod_type,Function.uncurry] at eq
  refine Eq.trans ?_ eq
  simp only [bil,Finset.mul_sum,ribbon]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem ribbon_orders (a : ℕ) (ha : 0 < a) (hl : l = 2*a+1) :
    Harborth.FourColumn.Orders (ribbon D K) := by
  have eq : l = 2*(a-1)+3 := by omega
  clear hl; subst l
  intro i
  exact NoPole.order (K:=K) (b:=a-1) D i rfl

#print axioms ribbon_adj
#print axioms ribbon_orthogonal
#print axioms ribbon_orders
end
end Harborth.BasePaper.Spoke.Four
