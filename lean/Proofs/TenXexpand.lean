import TenRecoverFactor
namespace Harborth.EvenStage.Ten
open Harborth.BasePaper.Spoke Finset
noncomputable section
variable {K : Type} [Field K] {D : Data K 9 10} {J B : Arr K}
set_option maxHeartbeats 1800000

open Recovery

theorem xexpand [CharP K 2] (fit : Fits D J) (fin : Final J) (P : Fin 3 → Fin 3 → K)
    (eq : P 2 = cubic J) :
    ∃ C : Fin 3 → Fin 4 → Fin 2 → K, ∀ s v y,
      colStrip J 5 s v y + (s+y)*value P s v =
        ∑ k, ∑ q, ∑ l, C k q l * s^k.val * v^q.val * y^l.val := by
  let A (k : Fin 3) (q : Fin 4) (l : Fin 2) :=
    J 5 ⟨q.val,by omega⟩ ⟨k.val,by omega⟩ ⟨l.val,by omega⟩
  let p (k : Fin 3) (q : Fin 4) := if h : q.val < 3 then P k ⟨q.val,h⟩ else 0
  let C (k : Fin 3) (q : Fin 4) (l : Fin 2) := A k q l +
    if l = 1 then p k q else if k = 0 then 0 else p ⟨k.val-1,by omega⟩ q
  refine ⟨C,?_⟩
  intro s v y
  have row (k : Fin 3) (l : Fin 2) :
      V J ⟨k.val,by omega⟩ ⟨l.val,by omega⟩ v = ∑ q, A k q l * v^q.val := by
    have kill (j : Fin 7) (hj : 4 ≤ j.val) :
        J 5 j ⟨k.val,by omega⟩ ⟨l.val,by omega⟩ = 0 := by
      by_contra nz
      have b := fit.cap _ _ _ _ nz
      unfold Cap at b
      have five : (5 : OrderOne.Shift.I 6).val = 5 := rfl
      omega
    simp [Fin.sum_univ_succ,A,V,kill 4 (by decide),kill 5 (by decide),kill 6 (by decide)]
  have row' (k : Fin 3) (l : Fin 2) :
      V J (Fin.castLE (by decide) k) (Fin.castLE (by decide) l) v = ∑ q, A k q l * v^q.val :=
    row k l
  have neg := (leading fin P eq v).trans (CharTwo.neg_eq _).symm
  rw [expand fit fin,neg]
  have h0 : V J 0 0 v = _ := row' 0 0
  have h1 : V J 1 0 v = _ := row' 1 0
  have h2 : V J 2 0 v = _ := row' 2 0
  have h3 : V J 0 1 v = _ := row' 0 1
  have h4 : V J 1 1 v = _ := row' 1 1
  have h5 : V J 2 1 v = _ := row' 2 1
  rw [h0,h1,h2,h3,h4,h5]
  simp [C,p,value,Fin.sum_univ_succ]
  ring
#print axioms xexpand
end
end Harborth.EvenStage.Ten

