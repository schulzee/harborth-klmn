import TwoEven47InjectSystem
import TwoEven47ProductTests
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 Finset
noncomputable section
variable {a b j i : ℕ} {G : B1 a b} {T U V : Tail a b} {D : Poly a b}
set_option maxHeartbeats 1000000

theorem from_table {P : Path.Powers → Prop} {L : Ordered.Slot a b}
    (h : L ∈ Ordered.spanOf P) :
    ∃ f : Poly a b, f ∈ span a b (fun x y s t => P ⟨y,x,t,s⟩) ∧ tab f = L := by
  induction h using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨e,he,rfl⟩ := hf
    exact ⟨mono e.s e.u e.y e.v,mono_mem he,tab_mono ..⟩
  | zero => exact ⟨0,Submodule.zero_mem _,map_zero _⟩
  | add _ _ _ _ p q =>
    obtain ⟨f,hf,rfl⟩ := p
    obtain ⟨g,hg,rfl⟩ := q
    exact ⟨_,Submodule.add_mem _ hf hg,map_add _ _ _⟩
  | smul c _ _ p =>
    obtain ⟨f,hf,rfl⟩ := p
    exact ⟨_,Submodule.smul_mem _ c hf,map_smul _ _ _⟩

def finiteTail (j : ℕ) (f : ℕ → Poly a b) : Tail a b where
  e i := if i ≤ j then f i else 0
  r i := ∑ h ∈ range (j+1-i), v ^ h * f (i+h)
  recurs i := by
    split
    · rw [show j+1-i = (j+1-(i+1))+1 by omega,sum_range_succ']
      simp only [pow_zero,one_mul,add_zero,mul_sum,pow_succ',mul_assoc]
      rw [add_comm]
      congr 1
      apply sum_congr rfl; intro h _
      rw [show i+(h+1)=i+1+h by omega]
    · simp [show j+1-i = 0 by omega,show j+1-(i+1)=0 by omega]
  finite := ⟨j+1, fun i hi => by simp [Nat.sub_eq_zero_of_le hi]⟩

theorem tab_finite {f : ℕ → Poly a b} {z : ℕ → Ordered.Slot a b}
    (h : ∀ i, i ≤ j → tab (f i) = z i) (i : ℕ) :
    tab ((finiteTail j f).r i) = Positive.tail j i z := by
  have hv : tab (v : Poly a b) = Positive.V a b := by
    funext q p t r; simp [tab_apply,v,Positive.V]
  simp only [finiteTail,Positive.tail,map_sum,map_mul,map_pow,hv]
  apply sum_congr rfl; intro n hn
  rw [h _ (by have := mem_range.mp hn; omega)]

end
end Harborth.TwoEven47.Inject
