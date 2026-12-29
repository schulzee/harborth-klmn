import EvenStageExchange
import PencilStars
import SymmetricEvenDetector

/-! A disk pairing with the rotations cut outside. It can be used
independently of the vertical cuts of the polygonal ribbon matrix. -/
namespace Harborth.BasePaper.Spoke.Convex
open Harborth.TripArc Harborth.Upper Harborth.EvenStage Finset
noncomputable section
open scoped Classical
variable {K : Type} [Field K] [CharP K 2] {l m n : ℕ}

abbrev Rim (l m : ℕ) := Fin l ⊕ Fin m

def arc (a b x : ℕ) : Prop :=
  (a < x ∧ x < b) ∨ (b < a ∧ (a < x ∨ x < b))

def bit (K : Type) [Field K] (p : Prop) : K := if p then 1 else 0

def alt (w : Rim l m → ℕ) (i j : Fin l) (p q : Fin m) : Prop :=
  ¬ (arc (w (.inl i)) (w (.inr p)) (w (.inl j)) ↔
     arc (w (.inl i)) (w (.inr p)) (w (.inr q)))

def Circular (D : Stars l m n) : Prop :=
  ∃ w : Rim l m → ℕ, Function.Injective w ∧
    ∀ i j p q, i ≠ j → p ≠ q → alt w i j p q → D.wt (.inl (i,p)) (.inl (j,q)) ≠ 0

def disk (K : Type) [Field K] (w : Rim l m → ℕ) : Pairing K l m := fun i p j q =>
  bit K (p = q ∨ arc (w (.inl i)) (w (.inr p)) (w (.inr q))) +
  bit K (arc (w (.inl i)) (w (.inr p)) (w (.inl j)))

variable (w : Rim l m → ℕ)
omit [CharP K 2] in
theorem disk_kill (A B : EdgeVec K l m) (h : cyclic B) :
    bil (disk K w) A B = 0 := by
  refine sum_eq_zero fun i _ => sum_eq_zero fun p _ => ?_
  simp only [disk,add_mul,sum_add_distrib,← mul_sum,h.1,mul_zero,add_zero]
  rw [sum_comm]
  simp [← mul_sum,h.2]

omit [CharP K 2] in
lemma disk_row (K : Type) [Field K] (i : Fin l) (p q : Fin m) :
    disk K w i p i q = bit K (p=q ∨ arc (w (.inl i)) (w (.inr p)) (w (.inr q))) := by
  have h : ¬arc (w (.inl i)) (w (.inr p)) (w (.inl i)) := by unfold arc; omega
  simp [disk,bit,h]

lemma disk_col (hw : Function.Injective w) (p : Fin m) (i j : Fin l) (ne : i ≠ j) :
    disk K w i p j p = bit K (arc (w (.inr p)) (w (.inl i)) (w (.inl j))) := by
  have x := hw.ne (show (.inl i : Rim l m) ≠ .inl j by simp [ne])
  have y := hw.ne (show (.inl i : Rim l m) ≠ .inr p by simp)
  have z := hw.ne (show (.inl j : Rim l m) ≠ .inr p by simp)
  simp only [disk,bit,true_or,if_true]
  split_ifs <;> first | (simp [CharTwo.add_self_eq_zero]; done) | (unfold arc at *; omega)

lemma disk_free (i j : Fin l) (p q : Fin m) (pq : p ≠ q) :
    disk K w i p j q = bit K (alt w i j p q) := by
  simp only [disk,bit,pq,false_or,alt]
  by_cases a : arc (w (.inl i)) (w (.inr p)) (w (.inr q)) <;>
    by_cases b : arc (w (.inl i)) (w (.inr p)) (w (.inl j)) <;>
      simp [a,b,CharTwo.add_self_eq_zero]

lemma alt_flip (hw : Function.Injective w) (i j : Fin l) (p q : Fin m)
    (ij : i ≠ j) (pq : p ≠ q) : alt w i j p q ↔ alt w j i q p := by
  have x := hw.ne (show (.inl i : Rim l m) ≠ .inl j by simp [ij])
  have y := hw.ne (show (.inr p : Rim l m) ≠ .inr q by simp [pq])
  have ne (i : Fin l) (p : Fin m) := hw.ne (show (.inl i : Rim l m) ≠ .inr p by simp)
  have := ne i p
  have := ne i q
  have := ne j p
  have := ne j q
  unfold alt arc
  omega

omit [CharP K 2] in
lemma arc_tour {a b c : Rim l m} (hw : Function.Injective w)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    bit K (arc (w a) (w b) (w c)) + bit K (arc (w a) (w c) (w b)) = 1 := by
  have := hw.ne ab
  have := hw.ne ac
  have := hw.ne bc
  unfold bit
  split_ifs <;> first | (simp; done) | (unfold arc at *; omega)

lemma disk_adj (hw : Function.Injective w) : Adjacency (disk K w) := by
  intro i p j q
  rw [CharTwo.sub_eq_add]
  by_cases ij : i=j
  · subst j
    by_cases pq : p=q
    · subst q; simp [CharTwo.add_self_eq_zero]
    rw [disk_row,disk_row]
    simp [pq,Ne.symm pq]
    exact arc_tour w (a:=.inl i) (b:=.inr p) (c:=.inr q) hw (by simp) (by simp) (by simp [pq])
  by_cases pq : p=q
  · subst q
    rw [disk_col w hw _ _ _ ij,disk_col w hw _ _ _ (Ne.symm ij)]
    simp only [if_neg ij,if_true,zero_add]
    exact arc_tour w hw (by simp) (by simp) (by simp [ij])
  rw [disk_free w _ _ _ _ pq,disk_free w _ _ _ _ (Ne.symm pq),
    alt_flip w hw i j p q ij pq,CharTwo.add_self_eq_zero]
  simp [ij,pq]


theorem disk_tour (hw : Function.Injective w) (i : Fin l) :
    Harborth.SixColumn.Tour (disk K w i · i ·) := by
  constructor
  · intro p q; simp only [disk_row]; unfold bit; split <;> simp
  · intro p q ne
    simpa [CharTwo.sub_eq_add,ne] using disk_adj (K:=K) w hw i p i q

theorem disk_col_tour (hw : Function.Injective w) (p : Fin m) :
    Harborth.SixColumn.Tour (fun i j => disk K w i p j p) := by
  constructor
  · intro i j
    by_cases ne : i = j
    · subst j; simp [disk_row,bit]
    simp only [disk_col w hw p i j ne]
    unfold bit; split <;> simp
  · intro i j ne
    simpa [CharTwo.sub_eq_add,ne] using disk_adj (K:=K) w hw i p j p

theorem disk_hit {D : Stars l m n}
    (hits : ∀ i j p q, i ≠ j → p ≠ q → alt w i j p q →
      D.wt (.inl (i,p)) (.inl (j,q)) ≠ 0)
    (i j : Fin l) (p q : Fin m) (ij : i ≠ j) (pq : p ≠ q)
    (nz : disk K w i p j q ≠ 0) : D.wt (.inl (i,p)) (.inl (j,q)) ≠ 0 := by
  apply hits i j p q ij pq
  by_contra h
  exact nz ((disk_free w i j p q pq).trans (if_neg h))

#print axioms disk_adj
#print axioms disk_kill
#print axioms disk_tour
#print axioms disk_col_tour
#print axioms disk_hit
end
end Harborth.BasePaper.Spoke.Convex
