import PoleCoefficientsDescent

/-! Recover each oriented coefficient from the function on the node grid. -/
namespace Harborth.PoleCoefficients
open Harborth.EvenStage Harborth.Paper1 Harborth.Paper2 Finset
noncomputable section
variable {K : Type} [Field K] {a d i L : ℕ} (D : Data K (2*a+1) (2*d))

def embed (t : Atom a d L) : Index a d × Index a d :=
  have h := t.property
  by
    simp only [orig,caps] at h
    exact ((⟨t.val.1.1,by omega⟩,⟨t.val.1.2,by omega⟩),
      (⟨t.val.2.1,by omega⟩,⟨t.val.2.2,by omega⟩))

lemma embed_inj : Function.Injective (embed (a:=a) (d:=d) (L:=L)) := by
  intro t z h
  apply Subtype.ext
  simpa only [embed,Prod.mk.injEq,Fin.mk.injEq,Prod.ext_iff,Fin.ext_iff] using h

lemma embed_asym (t z : Atom a d L) :
    ¬ ((embed t).1 = (embed z).2 ∧ (embed t).2 = (embed z).1) := by
  intro eq
  have ht := t.property
  have hz := z.property
  simp only [embed,Prod.mk.injEq,Fin.mk.injEq] at eq
  dsimp at ht hz; omega

lemma retrieve (J : Coeff K a d L) (t : Atom a d L) :
    probe D (embed t).1 (embed t).2 (eval J) = J t := by
  have eq : eval J = ∑ z, J z • (mon (embed z).1 (embed z).2 -
      mon (embed z).2 (embed z).1 : Func K) := by
    funext u s v y
    simp only [eval,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,mon,mono,alt,term,
      embed,mul_assoc]
  rw [eq,map_sum]
  simp only [map_smul,map_sub,probe_mon,if_neg (embed_asym t _),sub_zero,smul_eq_mul]
  rw [sum_eq_single_of_mem t (mem_univ _)]
  · simp
  intro z _ hz
  have ne : ¬ ((embed t).1 = (embed z).1 ∧ (embed t).2 = (embed z).2) :=
    fun e => hz (embed_inj (Prod.ext e.1 e.2)).symm
  rw [if_neg ne,mul_zero]

include D in
lemma eval_injective : Function.Injective (eval (K:=K) (a:=a) (d:=d) (L:=L)) := by
  intro J I h
  funext t
  rw [← retrieve D J t,← retrieve D I t,h]

include D in
lemma zero_of_eval {J : Coeff K a d L} (h : eval J = 0) : J = 0 := by
  funext t; rw [← retrieve D J t,h,map_zero]; rfl

variable [CharP K 2]

def columnTour (adj : Adjacency D.matrix) (b : Fin (2*d)) : Tournament (Fin (2*a+1)) where
  adj i j := if i = j then 0 else if D.bit i b j b then 1 else 0
  irrefl i := by simp
  complete i j ne := by
    have e := adj i b j b
    simp only [if_neg ne,if_neg (Ne.symm ne),Data.matrix,if_true,zero_add,CharTwo.sub_eq_add] at *
    cases h : D.bit i b j b <;> cases g : D.bit j b i b <;> simp [h,g,char2_add_self] at e ⊢

lemma order_column (adj : Adjacency D.matrix) : Ordered D (columnTour D adj) := by
  intro i p q h
  simp only [Data.matrix,columnTour,if_neg h]
  split <;> simp

end
end Harborth.PoleCoefficients
