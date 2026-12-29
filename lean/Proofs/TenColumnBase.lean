import TenDefs
import SevenColumnSquare
import EvenStageDivide

namespace Harborth.EvenStage.Ten
open Harborth.PoleCoefficients OrderOne.Shift Finset
noncomputable section
variable {K : Type} [Field K] {D : Data K 9 10} {J : Arr K}

structure Basic (D : Data K 9 10) (J : Arr K) : Prop where
  cap : ∀ i j k l, J i j k l ≠ 0 → Cap i.val j.val k.val l.val
  alt : Alt4 J
  cross : ∀ p i q j, p ≠ q → i ≠ j → D.bit p i q j = true →
    eval J (D.u i) (D.x p) (D.u j) (D.x q) = 0

lemma Fits.basic (F : Fits D J) : Basic D J := ⟨F.cap,F.alt,F.cross⟩

def Key (D : Data K 9 10) (J : Arr K) : Prop :=
  ∀ i j k l, J i j k l ≠ 0 →
    functional (a:=4) (d:=5) D (eval J) (mono i.val k.val j.val l.val) = 0 ∨
    functional (a:=4) (d:=5) D (eval J) (mono j.val l.val i.val k.val) = 0

lemma Basic.pairs (F : Basic D J) (M : Submodule K (Func K))
    (ok : ∀ i j k l, J i j k l ≠ 0 →
      mono i.val k.val j.val l.val + mono j.val l.val i.val k.val ∈ M) :
    eval J ∈ M := by
  let b (i j : I 6) (k l : I 5) :=
    if i < j ∨ (i=j ∧ k<l) then J i j k l else 0
  have e (i j k l) : b i j k l + b j i l k = J i j k l := by
    rcases lt_trichotomy i j with h|h|h
    · simp [b,h,h.ne,h.ne',h.not_gt]
    · subst j
      rcases lt_trichotomy k l with g|g|g
      · simp [b,g,g.not_gt]
      · subst l; simp [b,F.alt.2]
      · simpa [b,g,g.not_gt] using F.alt.1 i i l k
    · simpa [b,h,h.ne,h.ne',h.not_gt] using F.alt.1 j i l k
  have repr : eval J = ∑ i, ∑ j, ∑ k, ∑ l, b i j k l •
      (mono i.val k.val j.val l.val + mono j.val l.val i.val k.val : Func K) := by
    funext u s v y
    simp only [eval,OrderOne.Shift.val,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.add_apply,mul_add,sum_add_distrib]
    rw [sum_comm (f := fun i j => ∑ k, ∑ l, b i j k l * mono j.val l.val i.val k.val u s v y)]
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [sum_add_distrib]
    rw [sum_comm (f := fun k l => b j i k l * mono i.val l.val j.val k.val u s v y)]
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [← e i j k l]
    unfold mono; ring
  rw [repr]
  refine M.sum_mem fun i _ => M.sum_mem fun j _ => M.sum_mem fun k _ => M.sum_mem fun l _ => ?_
  by_cases z : J i j k l = 0
  · simp [b,z]
  exact M.smul_mem _ (ok i j k l z)

variable [CharP K 2]

def quotSpace (n b : ℕ) (g : Func K →ₗ[K] (K → K → K)) : Submodule K (Func K) where
  carrier := {W | Tri.Quot n b (g W)}
  zero_mem' := by simp only [Set.mem_ofPred_eq,map_zero]; exact Tri.quot_zero
  add_mem' := by
    intro x y u v
    simp only [Set.mem_ofPred_eq,map_add]
    exact Tri.Quot.add u v
  smul_mem' := by
    intro c x u
    simp only [Set.mem_ofPred_eq,map_smul]
    exact Tri.Quot.scale u c

lemma Basic.row_bound (F : Basic D J) {b : ℕ}
    (bound : ∀ i j k l, J i j k l ≠ 0 → i.val ≤ b) (s : K) :
    Tri.Quot 10 b (fun u v => eval J u s v s) := by
  let g : Func K →ₗ[K] (K → K → K) :=
    { toFun := fun W u v => W u s v s
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  suffices eval J ∈ quotSpace 10 b g from this
  apply F.pairs
  intro i j k l ne
  have c := (F.cap i j k l ne).1
  have pair : Tri.Quot 10 b (fun x y : K => x^i.val*y^j.val+x^j.val*y^i.val) := by
    rcases le_total j.val i.val with a|a
    · exact Tri.quot_basis _ _ a (bound i j k l ne) (by omega)
    convert Tri.quot_basis (K:=K) (n:=10) _ _ a
      (bound j i l k (by rwa [F.alt.1 j i l k])) (by omega) using 1
    funext x y; exact add_comm _ _
  change Tri.Quot 10 b (fun u v => (mono i.val k.val j.val l.val + mono j.val l.val i.val k.val : Func K) u s v s)
  convert pair.scale (s^k.val*s^l.val) using 1
  funext x y; simp only [Pi.add_apply,mono]; ring

lemma Basic.row_quotient (F : Basic D J) (s : K) :
    Tri.Quot 10 6 (fun u v => eval J u s v s) :=
  F.row_bound (fun i _ _ _ _ => Nat.le_of_lt_succ i.isLt) s

lemma Fits.row_quotient (F : Fits D J) (s : K) :
    Tri.Quot 10 6 (fun u v => eval J u s v s) := F.basic.row_quotient s

lemma Basic.col_bound (F : Basic D J) {b : ℕ}
    (bound : ∀ i j k l, J i j k l ≠ 0 → k.val ≤ b) (z : K) :
    Tri.Quot 9 b (fun u v => eval J z u z v) := by
  let g : Func K →ₗ[K] (K → K → K) :=
    { toFun := fun W u v => W z u z v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  suffices eval J ∈ quotSpace 9 b g from this
  apply F.pairs
  intro i j k l ne
  have c := (F.cap i j k l ne).2.1
  have pair : Tri.Quot 9 b (fun x y : K => x^k.val*y^l.val+x^l.val*y^k.val) := by
    rcases le_total l.val k.val with a|a
    · exact Tri.quot_basis _ _ a (bound i j k l ne) (by omega)
    convert Tri.quot_basis (K:=K) (n:=9) _ _ a
      (bound j i l k (by rwa [F.alt.1 j i l k])) (by omega) using 1
    funext x y; exact add_comm _ _
  change Tri.Quot 9 b (fun u v => (mono i.val k.val j.val l.val + mono j.val l.val i.val k.val : Func K) z u z v)
  convert pair.scale (z^i.val*z^j.val) using 1
  funext x y; simp only [Pi.add_apply,mono]; ring

lemma Basic.col_quotient (F : Basic D J) (z : K) :
    Tri.Quot 9 5 (fun u v => eval J z u z v) :=
  F.col_bound (fun _ _ k _ _ => Nat.le_of_lt_succ k.isLt) z

lemma Fits.col_quotient (F : Fits D J) (z : K) :
    Tri.Quot 9 5 (fun u v => eval J z u z v) := F.basic.col_quotient z

end
end Harborth.EvenStage.Ten
