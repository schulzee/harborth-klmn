import TenFirstSplit
namespace Harborth.EvenStage.Ten
open Harborth.Paper1 Harborth.PoleCoefficients Finset
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {D : Data K 9 10} {J B : Arr K}
    {P : Pairing K 9 10}
set_option maxHeartbeats 1800000

def low1 (B : Arr K) :=
  ∀ i j k l, B i j k l ≠ 0 → 4 ≤ k.val → i.val ≤ 3

lemma first_deg (cap : Cap1 B) (low : low1 B) :
    ∃ A : Fin 4 → Fin 2 → K, ∀ u v y,
      rowStrip B 5 u v y = ∑ i, ∑ j, A i j * u ^ i.val * y ^ j.val := by
  let f : Fin 4 → Fin 7 := Fin.castLE (by decide)
  let g : Fin 2 → Fin 6 := Fin.castLE (by decide)
  refine ⟨fun i l => B (f i) 0 5 (g l),?_⟩
  intro u v y
  have eq : rowStrip B 5 u v y = ∑ i, ∑ l, B i 0 5 l * u^i.val * y^l.val := by
    unfold rowStrip
    refine sum_congr rfl fun i _ => ?_
    rw [sum_eq_single_of_mem 0 (mem_univ _)]
    · rw [sum_eq_single_of_mem 5 (mem_univ _)]
      · simp
      intro k _ ne
      have hk : k.val ≠ 5 := fun e => ne (Fin.ext e)
      simp [hk]
    intro j _ ne
    refine sum_eq_zero fun k _ => sum_eq_zero fun l _ => ?_
    split_ifs with e
    · have z : B i j k l = 0 := by
        by_contra h
        have := cap i j k l h
        exact ne (Fin.ext (show j.val = 0 by omega))
      simp [z]
    rfl
  rw [eq]
  symm
  apply Fintype.sum_of_injective f (fun _ _ e => Fin.ext (congrArg (Fin.val (n:=7)) e))
  · intro i out
    refine sum_eq_zero fun l _ => ?_
    have z : B i 0 5 l = 0 := by
      by_contra h
      have := low i 0 5 l h (by decide)
      exact out ⟨⟨_,Nat.lt_succ_of_le this⟩,rfl⟩
    simp [z]
  intro i
  apply Fintype.sum_of_injective g (fun _ _ e => Fin.ext (congrArg (Fin.val (n:=6)) e))
  · intro l out
    have z : B (f i) 0 5 l = 0 := by
      by_contra h
      have := cap (f i) 0 5 l h
      have : l.val < 2 := by norm_num at *; omega
      exact out ⟨⟨_,this⟩,rfl⟩
    simp [z]
  intro l
  rfl

variable [CharP K 2] [Infinite K]

lemma first_boost (r : Row) (t : Col) (ind : D.JointIndependent)
    (div : ∀ u s v y, eval J u s v y = (u-v)*eval B u s v y)
    (cap : Cap1 B) (low : low1 B) (extra : HorizExtra D r t J)
    (z : ∀ p q l : ℕ, p ≤ 3 → q ≤ 4 → l ≤ 2 →
      raw (D.along (root r t)) p q 2 l (eval J) = 0)
    (p q l : ℕ) (a : p ≤ 2) (b : q ≤ 5) (c : l ≤ 4) :
    raw (D.along (root r t)) p q 2 l (eval J) = 0 := by
  obtain ⟨C,hC⟩ := first_deg cap low
  let Q := fun u y => ∑ i, ∑ j, C i j * u ^ i.val * y ^ j.val
  have hs (u v y) : rowStrip J 5 u v y = (u+v) * Q u y := by
    rw [rowStrip_divide div,hC]
  have mom (i j h : ℕ) (h1 : i ≤ 3) (h2 : j ≤ 4) (h3 : h ≤ 2) :
      VV D r (fun u v y => (u+v)*Q u y*u^i*v^j*y^h) = 0 := by
    have e := z i j h h1 h2 h3
    rw [raw_split D J r t _ _ _ h1 (fun _ => extra j h h2 h3)] at e
    simpa only [hs] using e
  rw [raw_split D J r t _ _ _ (by omega) (fun e => by omega)]
  simp only [hs]
  exact one_boost D ind r Q ⟨C,fun _ _ => rfl⟩ mom p q l (by omega) b c
end
end Harborth.EvenStage.Ten
