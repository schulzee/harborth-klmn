import SevenFirstPath
namespace Harborth.BasePaper.Spoke.Seven
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage Harborth.ResidueDouble
open Harborth.PoleCoefficients Finset
noncomputable section
variable {K : Type} [Field K] {d n : ℕ}

variable [CharP K 2]
variable (D : Data K 7 (2*d)) (C : Coeff K 3 d 2)
variable (A : Horiz K d) (r : Fin 7)
  (splitD : ∀ a i b j, D.lift a i b j = A a b j + D.matrix r i b j)
  (hd : 5 ≤ d) (deg : ∀ v, Deg (d-3) (fun u => topH C u v))
variable (keys : D.Keys 1 C)

def firstShift (p q k l : ℕ) := term D C (p+1) q k l + term D C p (q+1) k l

lemma step_eq (p q k l : ℕ) :
    firstShift D C p q (k+1) l + firstShift D C p q k (l+1) = D.key C p q k l := by
  rw [← raw_key]
  simp only [firstShift,term,raw,LinearMap.comp_apply,LinearMap.mul_apply',← map_add]
  congr 1
  funext u s v y
  simp only [Pi.add_apply,Pi.mul_apply,mono,pow_succ,CharTwo.sub_eq_add]
  ring

include splitD hd deg keys
lemma transport (p q k l : ℕ) (hp : p+2 < d) (hq : q+2 < d) (hk : k ≤ 3)
    (hs : k+l ≤ 6) : firstShift D C p q k l = 0 := by
  induction k generalizing l with
  | zero =>
    rw [firstShift,term_zero D C A r splitD hd deg _ _ _ _ (by omega) (by omega),
      term_zero D C A r splitD hd deg _ _ _ _ (by omega) (by omega),add_zero]
  | succ k ih =>
    by_cases low : k = 0
    · rw [firstShift,term_zero D C A r splitD hd deg _ _ _ _ (by omega) (by omega),
        term_zero D C A r splitD hd deg _ _ _ _ (by omega) (by omega),add_zero]
    have eq := step_eq D C p q k l
    rw [ih (l+1) (by omega) (by omega),add_zero,keys (2-k) (by omega)
      p q k l (by omega) (by omega) (by omega) (by omega)] at eq
    exact eq

lemma pair_zero (p q k l : ℕ) (hp : p+1 < d) (hq : q+1 < d)
    (hk : k ≤ 3) (hl : l ≤ 3) :
    term D C p q k l + term D C q p k l = 0 := by
  have mv (m i j : ℕ) (hi : i+m+1 < d) (hj : j+m+1 < d) :
      term D C (i+m) j k l = term D C i (j+m) k l := by
    induction m generalizing j with
    | zero => rfl
    | succ m ih =>
      have step := transport D C A r splitD hd deg keys (i+m) j k l
        (by omega) (by omega) hk (by omega)
      rw [firstShift,← CharTwo.sub_eq_add,sub_eq_zero] at step
      rw [← Nat.add_assoc,step,ih (j+1) (by omega) (by omega),
        show j+1+m = j+(m+1) by omega]
  rw [← CharTwo.sub_eq_add,sub_eq_zero]
  rcases le_total p q with h|h
  · symm
    simpa only [show p+(q-p) = q by omega] using mv (q-p) p p (by omega) (by omega)
  · simpa only [show q+(p-q) = p by omega] using mv (p-q) q q (by omega) (by omega)

end
end Harborth.BasePaper.Spoke.Seven

