import PencilMaps
namespace Harborth.BasePaper.Pencil
open Harborth.Upper Harborth.Ribbon
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {l m n a b c A B C : ℕ}
    (L : Nodes K l m n) (D : TripArc.Stars l m n)

lemma split_local (a b c : ℕ) (f : AltIndex (h a b c) → K) (e d) :
    atPair L a b c f e d * D.matrix K e d =
      localPart L D a b c (restrictAll L a b c f) e d +
      atPair L a b c f e d * (D.wt e d : K) := by
  by_cases h : Upper.Separate e d
  · rw [D.matrix_free h,localPart,if_pos h,zero_add]
  · obtain ⟨x,y⟩ := shares h
    have hz : D.wt e d = 0 := Classical.byContradiction fun nz => h (TripArc.Stars.sep nz)
    rw [hz,Nat.cast_zero,mul_zero,add_zero,localPart,if_neg h,restriction_eval L _ _ _ _ x y]

omit [CharP K 2] in
lemma pair_tensor (a b c : ℕ) (f : Tensor K (h a b c)) (e d : Edge l m n) :
    pairing f (row L a b c e) (row L a b c d) =
      tensorEval (fun i e => row L a b c e i) (fun p => f p.1 p.2) e d := by
  rw [tensorEval,Fintype.sum_prod_type]
  rfl

def term (a b c A B C : ℕ) (f : AltIndex (h a b c) → K) (z : Tensor K (h A B C))
    (e d : Edge l m n) :=
  μ L e * μ L d * atPair L a b c f e d * pairing z (row L A B C d) (row L A B C e)

lemma orthogonal (hl : a+A+1=l) (hm : b+B+1=m) (hn : c+C+1=n)
    (f : AltIndex (h a b c) → K) (z : Tensor K (h A B C)) :
    ∑ e, ∑ d, term L a b c A B C f z e d * D.matrix K e d = 0 := by
  simp only [term,atPair,pair_tensor]
  exact D.matrix_tensor _ _ (μ L)
    (fun i j => product_cycle L hl hm hn (monIdx a b c i) (monIdx A B C j)) _ _

lemma ordered_eq (a b c A B C : ℕ) (f : AltIndex (h a b c) → K) (z : Tensor K (h A B C)) :
    ∑ e, ∑ d, term L a b c A B C f z e d * (D.wt e d : K) =
      xq L D A B C (symmMap K _ z) (xp L D a b c f) := by
  rw [crossing_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [term,xp,LinearMap.coe_mk,AddHom.coe_mk,atPair,pair_J]
  rw [pair_symm f (row L a b c (ep D i).1) (row L a b c (ep D i).2)]
  ring

set_option maxHeartbeats 800000 in
theorem balance (hl : a+A+1=l) (hm : b+B+1=m) (hn : c+C+1=n)
    (f : AltIndex (h a b c) → K) (z : Tensor K (h A B C)) :
    Ymap L D a b c A B C z (restrictAll L a b c f) =
      xq L D A B C (symmMap K _ z) (xp L D a b c f) := by
  rw [← ordered_eq]
  have aux : Ymap L D a b c A B C z (restrictAll L a b c f) +
      (∑ e, ∑ d, term L a b c A B C f z e d * (D.wt e d : K)) = 0 := by
    rw [← orthogonal L D hl hm hn f z]
    simp only [Ymap,LinearMap.coe_mk,AddHom.coe_mk,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => ?_
    unfold term
    have eq := split_local L D a b c f e d
    linear_combination - μ L e * μ L d * pairing z (row L A B C d) (row L A B C e) * eq
  exact CharTwo.add_eq_zero.mp aux

#print axioms balance
end
end Harborth.BasePaper.Pencil
