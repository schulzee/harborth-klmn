import SevenFirstLift

/-! §5, Proposition on boundary cases. The first two divisions on each of
the seven rows and the common identity for the multiplier uQ_a. -/
namespace Harborth.BasePaper.Spoke.Seven
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage Harborth.ResidueDouble
open Harborth.PoleCoefficients Finset
noncomputable section
variable {K : Type} [Field K] {d n : ℕ}

variable [CharP K 2]
variable (D : Data K 7 (2*d)) (C : Coeff K 3 d 2)
theorem first (r : Fin 7) (t : Fin (2*d)) (hd : 5 ≤ d) (nx : ∀ a, D.x a ≠ 0)
    (ind : D.JointIndependent) (adj : Adjacency D.matrix)
    (hJ : C ∈ (D.along (root r t)).space 3 d 2 1)
    (tr : (D.along (root r t)).RowTrace (a:=3) adj (eval C))
    (deg : ∀ v, Deg (d-3) (fun u => topH C u v))
    (mom : SevenMoment.Moments D.x D.u D.matrix r (topH C)) :
    First (D.along (root r t)) (D.tournaments adj)
      (fun a b j => D.matrix a t b j - D.matrix r t b j) (eval C) (pStrip C) := by
  let E := D.along (root r t)
  let A : Horiz K d := fun a b j => D.matrix a t b j - D.matrix r t b j
  have spl (a i b j) : E.lift a i b j = A a b j + E.matrix r i b j :=
    lift_root D.matrix r t a i b j
  have ui : Tri.Independent E.u := by
    intro i
    obtain ⟨δ,_,h⟩ := ind 0 (fun j => if i=j then 1 else 0)
    exact ⟨δ,h⟩
  have h := first_div E C
  unfold Tri.Quot at h
  choose F hf hb hw fac using h
  have hq := fun a => second_div E C hd adj tr F fac ui a (hf a) (hb a) (hw a)
  unfold Tri.Quot at hq
  choose Q sq bq wq div using hq
  refine ⟨Q,fun a => ⟨sq a,bq a,wq a,?_⟩,?_⟩
  · intro u v
    refine (fac a u v).trans ?_
    rw [div]; ring
  · refine Eq.trans ?_ (lift_strip E C A r spl hd deg adj tr F fac mom)
    exact sum_congr rfl fun a _ =>
      local_strip E C A r spl hd deg hJ.2 adj tr F fac a (nx a) (Q a) (wq a) (div a)

#print axioms first

end
end Harborth.BasePaper.Spoke.Seven

