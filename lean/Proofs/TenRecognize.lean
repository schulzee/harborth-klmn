import TenShape
import TenCaps
import TenMoments

/-! Section 10. Recognition of the affine auxiliary systems, and of the
residual quadratic after extraction of the penultimate coefficient. -/
namespace Harborth.EvenStage.Ten
open Finset OrderOne.Shift Harborth.Paper1
noncomputable section
variable {K : Type} [Field K]

variable {D : Data K 9 10} {r : Row} {t : Col} {A J : Arr K} {δ n : ℕ}

def pick (A : Arr K) (δ n : ℕ) (h : δ+n ≤ 6) (a : Fin n) (g : Fin 3) :=
  A 6 ⟨g.val,by omega⟩ ⟨δ+a.val,by omega⟩ 0

def Window (A : Arr K) (δ n : ℕ) := ∀ i j k l, A i j k l ≠ 0 → i.val = 6 →
  δ ≤ k.val ∧ k.val < δ+n

lemma pick_ne (h : δ+n ≤ 6) (fit : Fits D A) (w : Window A δ n) (ne : ¬ NoG A) :
    pick A δ n h ≠ 0 := by
  intro zero
  apply ne
  intro i j k l hi
  by_contra nz
  have b := fit.cap i j k l nz
  unfold Cap at b
  have e := w i j k l nz hi
  have z := congrFun (congrFun zero ⟨k.val-δ,by omega⟩) ⟨j.val,by omega⟩
  unfold pick at z
  rw [show (⟨δ+(k.val-δ),_⟩ : I 5) = k by exact Fin.ext (by dsimp; omega),
      show (6 : I 6) = i by exact Fin.ext hi.symm,show (0 : I 5) = l by exact Fin.ext (show 0 = l.val by omega)] at z
  exact nz z

lemma pick_val (h : δ+n ≤ 6) (fit : Fits D A) (w : Window A δ n) (s v y : K) :
    colStrip A 6 s v y = s^δ * value (pick A δ n h) s v := by
  let a : Fin n → I 5 := fun k => ⟨δ+k.val,by omega⟩
  let b : Fin 3 → I 6 := fun j => ⟨j.val,by omega⟩
  have ha : Function.Injective a := fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
  have hb : Function.Injective b := fun _ _ e => Fin.ext (congrArg (fun z : I 6 => z.val) e)
  unfold colStrip
  rw [sum_eq_single_of_mem 6 (mem_univ _) (by
    intro i _ ne; simp [show i.val ≠ 6 from fun h => ne (Fin.ext h)])]
  simp only [show (6:I 6).val = 6 by rfl,if_true,value,mul_sum]
  symm
  rw [sum_comm]
  apply Fintype.sum_of_injective b hb
  · intro j out
    refine sum_eq_zero fun k _ => sum_eq_zero fun l _ => ?_
    have z : A 6 j k l = 0 := by
      by_contra ne
      have := fit.cap _ _ _ _ ne
      unfold Cap at this
      rw [show (6 : I 6).val = 6 by rfl] at this
      exact out ⟨⟨j.val,by omega⟩,rfl⟩
    rw [z,zero_mul,zero_mul,zero_mul]
  intro j
  apply Fintype.sum_of_injective a ha
  · intro k out
    refine sum_eq_zero fun l _ => ?_
    have z : A 6 (b j) k l = 0 := by
      by_contra ne
      have := w _ _ _ _ ne rfl
      exact out ⟨⟨k.val-δ,by omega⟩,Fin.ext (by dsimp [a];omega)⟩
    rw [z,zero_mul,zero_mul,zero_mul]
  intro k
  rw [sum_eq_single_of_mem 0 (mem_univ _)]
  · simp only [a,b,pick,Fin.val_zero,pow_zero,pow_add];ring
  · intro l _ ne
    have z : A 6 (b j) (a k) l = 0 := by
      by_contra nz
      have := fit.cap _ _ _ _ nz
      unfold Cap at this
      rw [show (6 : I 6).val = 6 by rfl] at this
      exact ne (Fin.ext (show l.val = 0 by omega))
    rw [z,zero_mul,zero_mul,zero_mul]

variable [CharP K 2]

lemma pick_aux (h : δ+n ≤ 6) (fit : Fits (D.along (root r t)) A) (w : Window A δ n) :
    Aux D r t (fun s v => s^δ * value (pick A δ n h) s v) := by
  intro a q b ha hq hb
  simpa only [pick_val h fit w] using fit.momG a q b ha hq hb

lemma case_split (fit : Fits (D.along (root r t)) J) (fin : Final J)
    (fitA : Fits (D.along (root r t)) A)
    (capA : ∀ i j k l, A i j k l ≠ 0 → CapCol i.val j.val k.val l.val) :
    CaseI D r t J ∨ (NoG J ∧ NoG A) := by
  by_cases ng : NoG J
  · by_cases na : NoG A
    · exact .inr ⟨ng,na⟩
    have w : Window A 2 2 := by
      intro i j k l ne hi
      have := capA _ _ _ _ ne
      unfold CapCol at this
      omega
    exact .inl ⟨2,_,.inr rfl,pick_ne (by decide) fitA w na,pick_aux _ fitA w,.inl ng⟩
  have w : Window J 0 2 := by
    intro i j k l ne hi
    have := (fin _ _ _ _ ne).2.1 hi
    omega
  refine .inl ⟨0,_,.inl rfl,pick_ne (by decide) fit w ng,pick_aux _ fit w,.inr ⟨rfl,?_⟩⟩
  intro s v y
  simpa only [pow_zero,one_mul] using pick_val (by decide) fit w s v y

lemma recognizeII (ng : NoG J) (fitA : Fits (D.along (root r t)) A)
    (capA : ∀ i j k l, A i j k l ≠ 0 → i.val = 6 → k.val ≤ 2) :
    CaseI D r t J ∨ (∃ P : Fin 3 → Fin 3 → K, Aux D r t (value P) ∧
      P 2 = (fun g => A ⟨6,by decide⟩ ⟨g.val,by omega⟩ ⟨2,by decide⟩ ⟨0,by decide⟩) ∧
      (P 2 = 0 → NoG A)) := by
  have w : Window A 0 3 := by
    intro i j k l ne hi
    have := capA _ _ _ _ ne hi
    omega
  by_cases h : pick A 0 3 (by decide) 2 = 0 ∧ ¬ NoG A
  · have small : Window A 0 2 := by
      intro i j k l ne hi
      have := capA _ _ _ _ ne hi
      have b := fitA.cap _ _ _ _ ne
      unfold Cap at b
      by_contra bad
      have z := congrFun h.1 ⟨j.val,by omega⟩
      unfold pick at z
      rw [show (6:I 6) = i by exact Fin.ext hi.symm,show (0:I 5) = l by exact Fin.ext (show 0 = l.val by omega),
        show (⟨0+(2:Fin 3).val,_⟩ : I 5) = k by exact Fin.ext (show 2 = k.val by omega)] at z
      exact ne z
    exact .inl ⟨0,_,.inl rfl,pick_ne (by decide) fitA small h.2,pick_aux _ fitA small,.inl ng⟩
  refine .inr ⟨pick A 0 3 (by decide),?_,rfl,fun z => by_contra fun ne => h ⟨z,ne⟩⟩
  simpa only [pow_zero,one_mul] using pick_aux (by decide) fitA w

#print axioms case_split
#print axioms recognizeII

end
end Harborth.EvenStage.Ten
