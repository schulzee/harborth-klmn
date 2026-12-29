import SplitAllMarkedCols
namespace Harborth.SplitAll.Marked
open Harborth.Paper1 Harborth.Paper2 Harborth.Paper2.Balanced Harborth.EvenStage
open Finset Polynomial
noncomputable section
variable {K : Type} [Field K] [CharP K 2]
set_option maxHeartbeats 2000000

def rb (p : R) := decide (9 ≤ p.val)
def cb (i : J) := decide (8 ≤ i.val)
def wp (K : Type) [Field K] (p : R) : K := if 17 ≤ p.val then 1 else 0
def wm (K : Type) [Field K] (p : R) : K := if 9 ≤ p.val ∧ p.val < 13 then 1 else 0
def zp (K : Type) [Field K] (i : J) : K := if 12 ≤ i.val then 1 else 0
def zm (K : Type) [Field K] (i : J) : K := if i.val = 8 then 1 else 0
def bp (K : Type) [Field K] (i j : J) : K :=
  if 2 ≤ i.val ∧ i.val < j.val ∧ j.val < 8 then 1 else 0
def bm (K : Type) [Field K] (i j : J) : K :=
  if (10 ≤ j.val ∧ j.val < i.val ∧ i.val < 15) ∨ (i.val = 1 ∧ j.val = 0) then 1 else 0
def fp (K : Type) [Field K] (p q : R) : K :=
  if (p.val < q.val ∧ q.val < 6) ∨ (p = 17 ∧ q = 18) then 1 else 0
def fm (K : Type) [Field K] (p q : R) : K :=
  if 9 ≤ q.val ∧ q.val < p.val ∧ p.val < 16 then 1 else 0

def perturb (W : R → K) (Z : J → K) (B : J → J → K) (A : R → R → K) : Pairing K 19 16 :=
  fun p i q j => W p * B j i + W q * B i j + Z i * A q p + Z j * A p q

def hard (K : Type) [Field K] : Pairing K 19 16 :=
  fun p i q j => table K rb cb p i q j +
    perturb (wp K) (zp K) (bp K) (fp K) p i q j + perturb (wm K) (zm K) (bm K) (fm K) p i q j

lemma sym (s : R → K) (p q : R) : rows s (s p) (s q) = rows s (s q) (s p) := by
  unfold rows;ring

lemma row_allowed (s : R → K) (hs : Function.Injective s) (p q : R)
    (h : rows s (s p) (s q) ≠ 0) : fp K p q = 0 ∧ fm K p q = 0 := by
  constructor
  · unfold fp
    apply if_neg
    rintro (⟨lt,b⟩|⟨rfl,rfl⟩)
    · have a : (F s).eval (s p) = 0 := (vanish s hs firstRows p).mpr (by simp [firstRows];omega)
      have c : (F s).eval (s q) = 0 := (vanish s hs firstRows q).mpr (by simp [firstRows,b])
      exact h (by simp [rows,G,a,c])
    exact h (special s)
  unfold fm
  apply if_neg
  rintro ⟨a,b,c⟩
  have e : (H s).eval (s p) = 0 := (vanish s hs lastRows p).mpr (by simp [lastRows];omega)
  have f : (H s).eval (s q) = 0 := (vanish s hs lastRows q).mpr (by simp [lastRows];omega)
  exact h (by simp [rows,e,f])

lemma col_allowed (i j : J) (h : ¬ (i.val < 8 ↔ j.val < 8)) : bp K i j = 0 ∧ bm K i j = 0 := by
  unfold bp bm
  constructor <;> apply if_neg <;> omega

lemma forced (s : R → K) (hs : Function.Injective s) (p q : R) (i j : J)
    (pq : p ≠ q) (ij : i ≠ j) (diff : ¬ (i.val < 8 ↔ j.val < 8))
    (hit : hard K p i q j ≠ 0) : rows s (s p) (s q) = 0 := by
  by_contra nz
  obtain ⟨a,b⟩ := row_allowed s hs p q nz
  obtain ⟨c,d⟩ := row_allowed s hs q p (by rw [sym];exact nz)
  obtain ⟨e,f⟩ := col_allowed (K:=K) i j diff
  obtain ⟨g,h⟩ := col_allowed (K:=K) j i (by tauto)
  have ne : cb i ≠ cb j := by simp [cb];omega
  exact hit (by simp [hard,perturb,table,entry,a,b,c,d,e,f,g,h,pq,ij,ne])

theorem witness (s : R → K) (u : J → K) (hs : Function.Injective s) (hu : Function.Injective u) :
    ∃ A Q : K → K → K, Box 8 8 A ∧ Box 8 8 Q ∧
      (∀ x y, A x y = A y x) ∧ (∀ x, A x x = 0) ∧ (∀ x y, Q x y = Q y x) ∧
      A (s 17) (s 0) * Q (u 0) (u 8) ≠ 0 ∧
      ∀ p i q j, p ≠ q → i ≠ j → hard K p i q j ≠ 0 →
        A (s p) (s q) * Q (u i) (u j) = 0 := by
  obtain ⟨Q,bq,symq,nzq,zero⟩ := columns s u hs hu
  refine ⟨rows s,Q,rows_box s,bq,fun x y => by unfold rows;ring,
    fun x => by simp [rows,mul_comm,CharTwo.add_self_eq_zero],symq,
    mul_ne_zero (nonzero s hs) nzq,?_⟩
  intro p i q j pq ij hit
  by_cases same : i.val < 8 ↔ j.val < 8
  · rw [zero i j ij same,mul_zero]
  rw [forced s hs p q i j pq ij same hit,zero_mul]

#print axioms witness
end
end Harborth.SplitAll.Marked
