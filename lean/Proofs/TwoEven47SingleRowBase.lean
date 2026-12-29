import TwoEven47GridCorrect
import TwoEven47BridgeRow
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 Finset
noncomputable section
variable {a b j : ℕ} {G : B1 a b} {z e : ℕ → Ordered.Slot a b}
set_option maxHeartbeats 1000000

theorem single_row {R C : Pred} {P : ℕ → Path.Powers → Prop}
    (shape : ∀ i, i ≤ j → z i ∈ Ordered.spanOf (P i))
    (size : ∀ i, i ≤ j → ∀ x y s t, P i ⟨y,x,t,s⟩ →
      dim a b i x y s t ∧ rim a b x y s t ∧ C x y (i+s) (i+t) ∧ x+1<a ∧ y+1<b)
    (same : ∀ i, 0 < i → e i = z i)
    (cor : e 0 + z 0 ∈ Ordered.spanOf (fun d => R d.s d.u d.y d.v))
    (gap : ∀ x y s t, R x y s t → dim a b 0 x y s t ∧ C x y s t)
    (ok : ∀ i, i ≤ j → ∀ x y s t, tbox a b i x y s t →
      Positive.M G (Ordered.wz a b * Positive.tail j i e * Ordered.mono ⟨y,x,t,s⟩) = 0) :
    ∃ T Z, Row G R C T Z ∧ tab Z = Positive.tail j 0 z := by
  have h (i : ℕ) : ∃ L : Poly a b, i ≤ j →
      L ∈ span a b (fun x y s t => P i ⟨y,x,t,s⟩) ∧ tab L = z i := by
    by_cases hi : i ≤ j
    · obtain ⟨L,hL⟩ := from_table (shape i hi)
      exact ⟨L,fun _ => hL⟩
    exact ⟨0,fun h => (hi h).elim⟩
  choose f hf using h
  obtain ⟨D,hD,eqD⟩ := from_table cor
  change D ∈ span a b R at hD
  let g := fun i => if i = 0 then D + f i else f i
  let Z := (finiteTail j f).r 0
  have eq : (finiteTail j g).r 0 = D + Z := by
    simp only [finiteTail,Z,Nat.sub_zero,zero_add,sum_range_succ',g,Nat.succ_ne_zero,
      if_false,if_true,pow_zero,one_mul]
    abel
  have both : Z ∈ span a b (fun x y s t => C x y s t ∧ x+1<a ∧ y+1<b) := by
    simp only [Z,finiteTail,Nat.sub_zero,zero_add]
    apply Submodule.sum_mem;intro i hi
    have h := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [show (v : Poly a b)^i = mono 0 0 i i by simp [mono,v,mul_pow]]
    apply shift_mem (hf i h).1
    intro x y s t p
    simpa only [zero_add] using (size i h x y s t p).2.2
  have cap : Z ∈ span a b C := span_mono (fun _ _ _ _ h => h.1) both
  refine ⟨finiteTail j g,Z,⟨finite_regular ?_ ?_ ok,?_,?_,cap,?_,
    span_mono (fun _ _ _ _ h => h.2) both⟩,tab_finite (fun i hi => (hf i hi).2) 0⟩
  · intro i hi
    unfold g;split
    · subst i
      rw [map_add,eqD,(hf _ hi).2,add_assoc,Positive.twice,add_zero]
    rw [same i (by omega),(hf _ hi).2]
  · intro i hi
    have s : f i ∈ span a b (dim a b i) := span_mono
      (fun x y s t h => (size i hi x y s t h).1) (hf _ hi).1
    unfold g;split
    · subst i;exact Submodule.add_mem _ (span_mono
        (fun x y s t h => (gap x y s t h).1) hD) s
    exact s
  · intro i hi
    simp only [finiteTail,g,if_neg hi.ne']
    split
    · rename_i h
      exact span_mono (fun x y s t p => (size i h x y s t p).2.1) (hf _ h).1
    exact Submodule.zero_mem _
  · rw [eq,add_assoc,CharTwo.add_self_eq_zero,add_zero];exact hD
  · rw [eq]
    exact Submodule.add_mem _ (span_mono (fun x y s t h => (gap x y s t h).2) hD) cap

#print axioms single_row
end
end Harborth.TwoEven47.Inject
