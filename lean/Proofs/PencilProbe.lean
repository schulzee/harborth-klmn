import PencilWitness
namespace Harborth.BasePaper.Pencil
open Harborth.Upper Harborth.Ribbon
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {l m n a b c A B C : ℕ}
    (L : Nodes K l m n) (D : TripArc.Stars l m n)

def other (v : V l m n) (e : Edge l m n) :=
  if v = (ends e).1 then (ends e).2 else (ends e).1

lemma unique_edge {e d : Edge l m n} {v w : V l m n}
    (he : incident v e) (hd : incident v d) (he' : incident w e) (hd' : incident w d)
    (ne : v ≠ w) : e = d := by
  rcases he with rfl|rfl <;> rcases he' with rfl|rfl <;> try contradiction
  all_goals
    rcases e with ⟨i,j⟩ | (⟨j,k⟩ | ⟨k,i⟩) <;>
      rcases d with ⟨p,q⟩ | (⟨q,t⟩ | ⟨t,p⟩) <;> simp [incident,ends] at hd hd' ⊢ <;> tauto

lemma other_incident {v : V l m n} {e : Edge l m n} (he : incident v e) :
    incident (other v e) e ∧ color v ≠ color (other v e) := by
  have h := edge_color e
  rcases he with rfl|rfl
  · simp [other,incident,h]
  · have ne : (ends e).2 ≠ (ends e).1 := fun eq => h (congrArg color eq.symm)
    simp [other,incident,ne,h.symm]

variable [CharP K 2]

lemma star_order {v : V l m n} {e d : Edge l m n} (he : incident v e) (hd : incident v d)
    (ne : e ≠ d) :
    D.matrix K e d = if D.order v (other v e) < D.order v (other v d) then 1 else 0 := by
  obtain ⟨ie,ce⟩ := other_incident he
  obtain ⟨id,cd⟩ := other_incident hd
  have diff : other v e ≠ other v d := by
    intro eq
    rw [← eq] at id
    exact ne (unique_edge he hd ie id (fun eq => ce (congrArg color eq)))
  rw [← D.matrix_star ce cd diff]
  unfold TripArc.Stars.matrix TripArc.Stars.pathOf
  have first (s : List Segment) : interaction K (D.pieces v (other v e)) s =
      interaction K (D.pieces (ends e).1 (ends e).2) s := by
    rcases he with rfl|rfl
    · simp [other]
    · have neq : (ends e).2 ≠ (ends e).1 := fun eq => edge_color e (congrArg color eq.symm)
      rw [other,if_neg neq,D.matrix_rev_first (edge_color e)]
  rw [first]
  rcases hd with rfl|rfl
  · simp [other]
  · have neq : (ends d).2 ≠ (ends d).1 := fun eq => edge_color d (congrArg color eq.symm)
    rw [other,if_neg neq,D.matrix_rev_second (edge_color d)]

def singleStar (a b c : ℕ) (v : V l m n) (f : AltIndex (cap a b c v) → K) :
    Vec K (U a b c l m n) := fun i =>
  let p := (localIdx a b c l m n).symm i
  if eq : p.1 = v then f (eq ▸ p.2) else 0

omit [CharP K 2] in
lemma single_here (v : V l m n) (f : AltIndex (cap a b c v) → K) :
    branch a b c (singleStar a b c v f) v = f := by
  funext i; unfold branch singleStar; rw [Equiv.symm_apply_apply]; simp

omit [CharP K 2] in
lemma single_there {v w : V l m n} (ne : w ≠ v) (f : AltIndex (cap a b c v) → K) :
    branch a b c (singleStar a b c v f) w = 0 := by
  funext i; simp [branch,singleStar,ne]


def ordered (D : TripArc.Stars l m n) (v : V l m n) (e d : Edge l m n) :=
  incident v e ∧ incident v d ∧ D.order v (other v e) < D.order v (other v d)

lemma local_probe (v : V l m n) (f : AltIndex (cap a b c v) → K) (e d : Edge l m n) :
    localPart L D a b c (singleStar a b c v f) e d =
      if ordered D v e d then pairing (hollow K _ f) (localVec L a b c v e) (localVec L a b c v d)
      else 0 := by
  by_cases eq : e = d
  · subst d
    simp [localPart,atStar,pair_diag,ordered]
  by_cases h : incident v e ∧ incident v d
  · obtain ⟨he,hd⟩ := h
    have ns : ¬Separate e d := by unfold incident at *; unfold Separate; grind
    obtain ⟨he',hd'⟩ := shares ns
    have hv : common e d = v := by
      by_contra hn
      exact eq (unique_edge he' hd' he hd hn)
    rw [localPart,if_neg ns,atStar,hv,single_here,star_order D he hd eq]
    simp [ordered,he,hd,mul_ite]
  · have ho : ¬ordered D v e d := fun p => h ⟨p.1,p.2.1⟩
    rw [if_neg ho,localPart]
    split
    · rfl
    · rename_i ns
      have ne : common e d ≠ v := fun he => h (he ▸ shares ns)
      simp [atStar,single_there ne,pairing]

def test (a b c A B C : ℕ) (v : V l m n) (z : Tensor K (h A B C))
    (f : AltIndex (cap a b c v) → K) :=
  ∑ e, ∑ d, if ordered D v e d then
    μ L e * μ L d * pairing (hollow K _ f) (localVec L a b c v e) (localVec L a b c v d) *
      pairing z (row L A B C d) (row L A B C e) else 0

theorem probe (v : V l m n) (z : Tensor K (h A B C))
    (hy : Ymap L D a b c A B C z = 0) (f : AltIndex (cap a b c v) → K) :
    test L D a b c A B C v z f = 0 := by
  have h := LinearMap.congr_fun hy (singleStar a b c v f)
  simpa only [test,Ymap,LinearMap.coe_mk,AddHom.coe_mk,local_probe,mul_ite,ite_mul,
    mul_zero,zero_mul,LinearMap.zero_apply] using h
#print axioms probe
end
end Harborth.BasePaper.Pencil
