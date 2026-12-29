import EightDefs
import EvenScalarDegrees
import ResidueDoubleBasics
namespace Harborth.EvenStage.Eight
open Finset OrderOne.Shift
noncomputable section
variable {K : Type} [Field K] {m : ℕ} {D : Data K (2*m+1) 8} {J : Arr K m}

private lemma box_sum {ι : Type} [Fintype ι] {a b c : ℕ}
    {f : ι → EvenScalar.Tri K} (h : ∀ i, EvenScalar.Box a b c (f i)) :
    EvenScalar.Box a b c (fun u v y => ∑ i, f i u v y) :=
  ⟨fun v y => ResidueDouble.Deg.sum (fun i => (h i).first v y),
   fun u y => ResidueDouble.Deg.sum (fun i => (h i).middle u y),
   fun u v => ResidueDouble.Deg.sum (fun i => (h i).last u v)⟩

lemma Fits.strip_box (f : Fits D J) (hm : 4 ≤ m) :
    EvenScalar.Box 4 1 (m-2) (strip J m) := by
  unfold strip
  apply box_sum; intro i; apply box_sum; intro j; apply box_sum; intro k; apply box_sum; intro l
  by_cases e : k.val = m ∧ J i j k l ≠ 0
  · have cap := f.cap i j k l e.2
    unfold Cap at cap
    simp only [e.1,if_true,mul_assoc]
    simpa only [mul_assoc] using (EvenScalar.Box.konst (J i j k l)).mul
      (EvenScalar.Box.powers i.val j.val l.val) (g:=4) (h:=1) (i:=m-2)
      (by omega) (by omega) (by omega)
  · have eq : ∀ u v y : K, (if k.val = m then J i j k l*u^i.val*v^j.val*y^l.val else 0) = 0 := by
      intro u v y
      split
      · next h => simp [show J i j k l = 0 from Classical.byContradiction fun a => e ⟨h,a⟩]
      · rfl
    simp_rw [eq]
    exact ⟨fun _ _ => EvenScalar.Deg.konst _,fun _ _ => EvenScalar.Deg.konst _,
      fun _ _ => EvenScalar.Deg.konst _⟩

def primary (J : Arr K m) : Poly K m := fun i l =>
  J ⟨i.val+2,by omega⟩ 0 ⟨m+1,by omega⟩ ⟨l.val,by omega⟩

lemma Fits.high (f : Fits D J) {i j k l} (ne : J i j k l ≠ 0) (hk : m < k.val) :
    2 ≤ i.val ∧ i.val ≤ 3 ∧ j.val = 0 ∧ k.val = m+1 ∧ l.val < m-2 := by
  have := f.cap i j k l ne
  unfold Cap at this
  have b := k.isLt
  unfold I at *
  omega

lemma Fits.low (f : Fits D J) (z : primary J = 0) (i j k l) (ne : J i j k l ≠ 0) :
    k.val ≤ m := by
  by_contra! hk
  obtain ⟨hi,hi',hj,hk',hl⟩ := f.high ne hk
  have e := congrFun (congrFun z ⟨i.val-2,by omega⟩) ⟨l.val,hl⟩
  unfold primary at e
  rw [show (⟨i.val-2+2,_⟩ : I 5) = i by exact Fin.ext (by dsimp;omega),
      show (0 : I 5) = j from Fin.ext hj.symm, show (⟨m+1,_⟩ : I (m+1)) = k from Fin.ext hk'.symm,
      show (⟨l.val,_⟩ : I (m+1)) = l from rfl] at e
  exact ne e

lemma Fits.strip_top (f : Fits D J) (u v y : K) :
    strip J (m+1) u v y = u^2 * value (primary J) u y := by
  let a (i : Fin 2) : I 5 := ⟨i.val+2,by omega⟩
  let b (l : Fin (m-2)) : I (m+1) := ⟨l.val,by omega⟩
  let k : I (m+1) := ⟨m+1,by omega⟩
  have ha : Function.Injective a := fun _ _ e => Fin.ext (Nat.add_right_cancel (congrArg Fin.val e))
  have hb : Function.Injective b := fun _ _ e => Fin.ext (congrArg (fun x : I (m+1) => x.val) e)
  simp only [strip,value,mul_sum]
  rw [← sum_subset (subset_univ (univ.image a)) (by
    intro i _ h
    refine sum_eq_zero fun j _ => sum_eq_zero fun t _ => sum_eq_zero fun l _ => ?_
    split
    · next e =>
      by_cases z : J i j t l = 0
      · simp [z]
      have := f.high z (by omega)
      exact (h (mem_image.mpr ⟨⟨i.val-2,by omega⟩,mem_univ _,Fin.ext (by simp [a];omega)⟩)).elim
    · rfl),sum_image ha.injOn]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem 0 (mem_univ _) (by
    intro j _ hj
    refine sum_eq_zero fun t _ => sum_eq_zero fun l _ => ?_
    split
    · next e =>
      by_cases z : J (a i) j t l = 0
      · simp [z]
      exact (hj (Fin.ext (f.high z (by omega)).2.2.1)).elim
    · rfl)]
  rw [sum_eq_single_of_mem k (mem_univ _) (by
    intro t _ ht
    exact sum_eq_zero fun l _ => if_neg fun e => ht (Fin.ext e))]
  rw [← sum_subset (subset_univ (univ.image b)) (by
    intro l _ hl
    by_cases z : J (a i) 0 k l = 0
    · simp [z]
    exact (hl (mem_image.mpr ⟨⟨l.val,(f.high z (by simp [k])).2.2.2.2⟩,mem_univ _,rfl⟩)).elim),
    sum_image hb.injOn]
  refine sum_congr rfl fun l _ => ?_
  simp only [k,a,b,primary,if_true,Fin.val_zero,pow_zero,pow_add]
  ring

#print axioms Fits.strip_box
#print axioms Fits.strip_top
end
end Harborth.EvenStage.Eight
