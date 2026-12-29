import EvenScalarWide
import EvenScalarA
namespace Harborth.EvenScalar.Grid
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage
noncomputable section
variable {K : Type} [Field K] {a d i : ℕ} {J L : EvenScalar.Coeff K}
variable {G : Grid K (2*a) (2*d)}

theorem Divide.sym (div : Divide J L) (ex : Exchange J) (f e g h : ℕ) :
    L f e g h = L g h f e := by
  induction h generalizing e with
  | zero =>
    have eq := ex.1 f (e+1) g 0
    simpa [div f (e+1) g 0,div g 0 f (e+1)] using eq
  | succ h ih =>
    have eq := ex.1 f (e+1) g (h+1)
    rw [div,div] at eq
    simp only [Nat.succ_pos,if_true,Nat.add_sub_cancel] at eq
    rw [ih (e+1),add_comm (L g h f (e+1)) (L g (h+1) f e)] at eq
    exact add_right_cancel eq

def commonTable (a d : ℕ) (J : EvenScalar.Coeff K) (x : K) : EvenStage.Tri K (2*d) :=
  fun p q => onDiag a J x p q

theorem commonTable_sym (sym : ∀ f e g h, L f e g h = L g h f e) (x : K) :
    EvenStage.Tri.Sym (commonTable a d L x) := by
  intro p q
  unfold commonTable onDiag
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun h _ => by
    rw [sym,mul_comm (x^h.val)]

theorem commonTable_bound (s : StageCaps a d i L) (x : K) :
    Wide.WideBound (commonTable a d L x) := by
  intro p q z
  unfold commonTable onDiag at z
  obtain ⟨e,_,nz⟩ := Finset.exists_ne_zero_of_sum_ne_zero z
  obtain ⟨h,_,w⟩ := Finset.exists_ne_zero_of_sum_ne_zero nz
  have := s _ _ _ _ (left_ne_zero_of_mul w)
  omega

def ordered (n : ℕ) : Tournament (Fin n) where
  adj p q := if p < q then 1 else 0
  irrefl _ := by simp
  complete p q ne := by
    rcases lt_or_gt_of_ne ne with t|t <;> simp [t,t.asymm]

variable [CharP K 2]
theorem exchange_of_common (ha : 3 ≤ a) (hd : 3 ≤ d)
    (s : StageCaps a d (i+1) L) (sym : ∀ f e g h, L f e g h = L g h f e)
    (zero : ∀ r p, commonTable a d L (G.s r) p p = 0) : Exchange L := by
  refine ⟨sym,?_⟩
  intro f e
  by_cases ok : f < 2*d ∧ e < 2*a
  · let A : EvenStage.Tri K (2*a) := fun j k => L f j f k
    have sy : EvenStage.Tri.Sym A := fun _ _ => sym _ _ _ _
    have bd : Wide.WideBound A := by
      intro j k nz
      have := s _ _ _ _ nz
      omega
    have atrow (r) : EvenStage.Tri.value A (G.s r) (G.s r) = 0 := by
      have h := zero r ⟨f,ok.1⟩
      let l (j k : ℕ) := L f j f k * (G.s r^j * G.s r^k)
      have cap (j k : ℕ) (w : a+2 ≤ j ∨ a+2 ≤ k) : l j k = 0 := by
        have z : L f j f k = 0 := by by_contra nz; have := s _ _ _ _ nz; omega
        simp [l,z]
      have reduce {m n : ℕ} (le : m ≤ n) (w : ℕ → K) (z : ∀ j ≥ m, w j = 0) :
          (∑ j : Fin n, w j.val) = ∑ j : Fin m, w j.val := by
        rw [Fin.sum_univ_eq_sum_range,Fin.sum_univ_eq_sum_range]
        symm; apply Finset.sum_subset (Finset.range_mono le)
        exact fun j _ nj => z j (by simp at nj; omega)
      simp only [EvenStage.Tri.value,A,mul_assoc]
      rw [reduce (show a+2 ≤ 2*a by omega) (fun j => ∑ k : Fin (2*a), l j k)
        (by intro j hj; simp [fun k => cap j k (.inl hj)])]
      refine Eq.trans ?_ h
      exact Finset.sum_congr rfl fun j _ => reduce (by omega) (l j) (fun k hk => cap j k (.inr hk))
    exact EvenStage.Tri.diagonal_coeff G.hs sy (ordered _) (Wide.diagonal_polynomial G.hs
      (by omega) bd atrow) ⟨e,ok.2⟩
  by_contra nz; have := s _ _ _ _ nz; omega

#print axioms exchange_of_common
end
end Harborth.EvenScalar.Grid
