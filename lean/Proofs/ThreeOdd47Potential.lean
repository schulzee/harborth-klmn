import StripFormOrder
import Even47Domain
import SpokeEvenPairing

/-! The Stars model permits nonsimple paths. The diagonal defects add to zero
around each triangle, so they are vertex differences. -/
namespace Harborth.ThreeOdd47
open Harborth.Upper Harborth.TripArc Harborth.BasePaper.Pencil
open Harborth.Even47 (F)
open Harborth.Ribbon Harborth.BasePaper
open scoped Classical
noncomputable section
variable {l m n a h : ℕ} (D : Stars l m n)

theorem adj (e f : Edge l m n) (ne : e ≠ f) (ns : ¬ Separate e f) :
    D.matrix F e f + D.matrix F f e = 1 := by
  obtain ⟨v,he,hf⟩ : ∃ v, incident v e ∧ incident v f := by
    by_contra h
    apply ns
    exact ⟨fun p => h ⟨_,Or.inl rfl,Or.inl p⟩,fun p => h ⟨_,Or.inl rfl,Or.inr p⟩,
      fun p => h ⟨_,Or.inr rfl,Or.inl p⟩,fun p => h ⟨_,Or.inr rfl,Or.inr p⟩⟩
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


def defect (e : Edge l m n) := D.matrix F e e - 1
abbrev ab (i : Fin l) (j : Fin m) : Edge l m n := .inl (i,j)
abbrev bc (j : Fin m) (k : Fin n) : Edge l m n := .inr (.inl (j,k))
abbrev ca (k : Fin n) (i : Fin l) : Edge l m n := .inr (.inr (k,i))

theorem defect_sum (i : Fin l) (j : Fin m) (k : Fin n) :
    defect D (ab i j) + defect D (bc j k) + defect D (ca k i) = 0 := by
  let e : Edge l m n := ab i j
  let f : Edge l m n := bc j k
  let g : Edge l m n := ca k i
  have x := adj D e f (by simp [e,f,ab,bc]) (by simp [e,f,Separate,ends])
  have y := adj D f g (by simp [f,g,bc,ca]) (by simp [f,g,Separate,ends])
  have z := adj D g e (by simp [g,e,ca,ab]) (by simp [g,e,Separate,ends])
  have t : D.matrix F e e + D.matrix F e f + D.matrix F e g +
      D.matrix F f e + D.matrix F f f + D.matrix F f g +
      D.matrix F g e + D.matrix F g f + D.matrix F g g = 0 := by
    let w (r : Edge l m n) := D.path _ _ (edge_color r)
    have s (r u : Edge l m n) := telescopeBoth F (w r) (w u)
    unfold Stars.matrix Stars.pathOf
    simp only [s]
    simp only [e,f,g,ends]
    ring_nf
    simp [show (2 : F) = 0 by decide]
  change D.matrix F e e - 1 + (D.matrix F f f - 1) + (D.matrix F g g - 1) = 0
  have six : (6 : F) = 0 := by decide
  linear_combination t - x - y - z - six

def potential (p : Fin l) (k : Fin n) : V l m n → F
  | .inl i => defect D (ca k i)
  | .inr (.inl j) => defect D (bc j k)
  | .inr (.inr t) => defect D (ca t p) + defect D (ca k p)

theorem ends_defect (p : Fin l) (q : Fin m) (k : Fin n) (e : Edge l m n) :
    potential D p k (PL.first e) + potential D p k (PL.lastV e) = defect D e := by
  have two : (2:F) = 0 := by decide
  rcases e with ⟨i,j⟩ | (⟨j,t⟩ | ⟨t,i⟩)
  · change defect D (ca k i) + defect D (bc j k) = defect D (ab i j)
    linear_combination defect_sum D i j k - defect D (ab i j) * two
  · change defect D (bc j k) + (defect D (ca t p) + defect D (ca k p)) = defect D (bc j t)
    linear_combination defect_sum D p j k - defect_sum D p j t + defect D (ca t p) * two
  · change defect D (ca t p) + defect D (ca k p) + defect D (ca k i) = defect D (ca t i)
    linear_combination defect_sum D p q t - defect_sum D p q k + defect_sum D i q k -
      defect_sum D i q t + defect D (ca k p) * two

#print axioms ends_defect
end
end Harborth.ThreeOdd47
