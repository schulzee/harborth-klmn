import PoleCoefficientsTwo
/-! A regular basis at the row-translation limit. A first column power
f forces m = max(0,f+1-d) row factors. Replace each of these by
1+t*s, and keep ordinary powers for the other factors. -/
namespace Harborth.PoleCoefficients
open Harborth.EvenStage Harborth.Paper1 Harborth.Paper2 Finset
noncomputable section
variable {K : Type} [Field K] {a d i L : ℕ}

def drop (d f : ℕ) := f+1-d

def eligible (a d L f e g h : ℕ) :=
  Allowed a d L 0 f e g h ∧ e+drop d f ≤ a ∧ h+drop d g ≤ a

def before (f e g h : ℕ) := f < g ∨ (f=g ∧ e<h)

abbrev Shape (a d L : ℕ) :=
  {t : Index a d × Index a d //
    eligible a d L t.1.1 t.1.2 t.2.1 t.2.2 ∧ before t.1.1 t.1.2 t.2.1 t.2.2}

open scoped Classical in
noncomputable instance shapeFinite : Fintype (Shape a d L) := by unfold Shape; infer_instance

def normalized {R : Type} [CommRing R] (d f e g h : ℕ) (t u s v y : R) :=
  u^f*s^e*(1+t*s)^drop d f * v^g*y^h*(1+t*y)^drop d g -
  u^g*s^h*(1+t*s)^drop d g * v^f*y^e*(1+t*y)^drop d f

def basis {R : Type} [CommRing R] (t : R) (z : Shape a d L) :=
  normalized d z.val.1.1 z.val.1.2 z.val.2.1 z.val.2.2 t

lemma basis_zero (z : Shape a d L) :
    basis (0:K) z = mon z.val.1 z.val.2 - mon z.val.2 z.val.1 := by
  funext u s v y; simp [basis,normalized,mon,mono]

def family (t : K) (c : Shape a d L → K) : Func K := ∑ z, c z • basis t z

lemma family_get (t : Shape a d L) (c : Shape a d L → K) (D : Data K (2*a+1) (2*d)) :
    probe D t.val.1 t.val.2 (family 0 c) = c t := by
  have no (z : Shape a d L) : ¬ (t.val.1=z.val.2 ∧ t.val.2=z.val.1) := by
    rintro ⟨h,g⟩
    have h1 := t.property.2
    have h2 := z.property.2
    rw [h,g] at h1
    unfold before at *; omega
  simp only [family,map_sum,basis_zero,map_smul,map_sub,probe_mon,if_neg (no _),
    sub_zero,smul_eq_mul]
  rw [sum_eq_single_of_mem t (mem_univ _)]
  · simp
  intro z _ hz
  rw [if_neg (show ¬ (t.val.1=z.val.1 ∧ t.val.2=z.val.2) from
    fun h => hz (Subtype.ext (Prod.ext h.1 h.2)).symm),mul_zero]

lemma family_alt [CharP K 2] (c : Shape a d L → K) :
    family 0 c ∈ Alternating a d L 0 := by
  apply Submodule.sum_mem
  intro z _
  apply Submodule.smul_mem
  have sc (U V : Func K) : U-V = U+V := by funext u s v y; exact CharTwo.sub_eq_add _ _
  rw [basis_zero,sc]
  exact Submodule.subset_span ⟨_,_,_,_,z.property.1.1,rfl⟩

def span (a d L : ℕ) (t : K) : Submodule K (Func K) :=
  Submodule.span K (Set.range (basis (a:=a) (d:=d) (L:=L) t))

lemma normal_mem (t : K) {f e g h : ℕ} (w : eligible a d L f e g h) :
    normalized d f e g h t ∈ span a d L t := by
  have ordered_mem (r k q l : ℕ) (h : eligible a d L r k q l) (o : before r k q l) :
      normalized d r k q l t ∈ span a d L t := by
    have caps := h
    unfold eligible Allowed Fits at caps
    let z : Shape a d L :=
      ⟨((⟨r,by omega⟩,⟨k,by omega⟩),(⟨q,by omega⟩,⟨l,by omega⟩)),h,o⟩
    exact Submodule.subset_span ⟨z,rfl⟩
  by_cases x : before f e g h
  · exact ordered_mem _ _ _ _ w x
  by_cases y : before g h f e
  · have w' : eligible a d L g h f e := by
      unfold eligible Allowed Fits at w ⊢; omega
    have eq : normalized d f e g h t = -normalized d g h f e t := by
      funext u s v y; simp [normalized]
    rw [eq]; exact Submodule.neg_mem _ (ordered_mem _ _ _ _ w' y)
  unfold before at x y
  obtain rfl : f=g := by omega
  obtain rfl : e=h := by omega
  have eq : normalized d f e f e t = 0 := by funext u s v y; simp [normalized]
  rw [eq]; exact Submodule.zero_mem _
end
end Harborth.PoleCoefficients
