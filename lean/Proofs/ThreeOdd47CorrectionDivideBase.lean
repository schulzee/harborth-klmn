import ThreeOdd47LiftGoal
import ThreeOdd47MaskPair
import ThreeOdd47Recover
import ThreeOdd47TransferSpan
namespace Harborth.ThreeOdd47.Slot.Lim
open Finset
noncomputable section
variable {a b i j k g h : ℕ} {G : B1 a b 1} {S T : Tail a b}
set_option maxHeartbeats 1200000

open Harborth.TwoEven47 (recover)

def projected (E : Poly a b) (P : Pred) (R : O a → O b → Poly a b) (D : Poly a b) : Prop :=
  ∃ U ∈ span a b P, ∃ c : O a → O b → K a b,
    D = E * U + ∑ i, ∑ j, c i j • R i j

theorem projected_span {E D : Poly a b} {P Q : Pred} {R : O a → O b → Poly a b}
    (hd : D ∈ span a b Q)
    (base : ∀ x y s t, Q x y s t → ∃ U ∈ span a b P, ∃ i j, mono x y s t = E * U + R i j) :
    projected E P R D := by
  unfold projected
  induction hd using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨x,y,s,t,h,rfl⟩ := h
    obtain ⟨U,hu,i,j,e⟩ := base _ _ _ _ h
    exact ⟨U,hu,fun k l => if i=k then if j=l then 1 else 0 else 0, by simp [ite_smul,e]⟩
  | zero => exact ⟨0,Submodule.zero_mem _,0,by simp⟩
  | add _ _ _ _ h g =>
    obtain ⟨U,hu,c,rfl⟩ := h
    obtain ⟨V,hv,d,rfl⟩ := g
    refine ⟨U+V,Submodule.add_mem _ hu hv,c+d,?_⟩
    simp only [Pi.add_apply,add_smul,sum_add_distrib,mul_add];ring
  | smul c _ _ h =>
    obtain ⟨U,hu,d,rfl⟩ := h
    refine ⟨c • U,Submodule.smul_mem _ _ hu,c • d,?_⟩
    simp [smul_add,mul_smul_comm,smul_sum,mul_smul]

theorem projected_clear {E D : Poly a b} {P : Pred} {R : O a → O b → Poly a b}
    (h : projected E P R D) (zero : ∀ p, atPair p p D = 0)
    (cut : ∀ p, atPair p p E = 0)
    (w : Grid a b → K a b) (nw : ∀ p, w p ≠ 0)
    (ev : ∀ p q i j, atPair (p,q) (p,q) (R i j) =
      y q ^ j.val * x p ^ i.val * w (p,q)) :
    ∃ U ∈ span a b P, D = E * U := by
  obtain ⟨U,hu,c,e⟩ := h
  have g (p : O a) (q : O b) : ∑ i : O a, (∑ j : O b, c i j * y q^j.val) * x p ^ i.val = 0 := by
    apply mul_right_cancel₀ (nw (p,q))
    rw [zero_mul,←zero (p,q),e,map_add,at_mul,cut,zero_mul,zero_add]
    simp only [map_sum,map_smul,smul_eq_mul,ev,sum_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have cx (q : O b) := recover (xin (a:=a) (h:=b)) (m:=2*a+1) (by simp [O])
    (fun i => ∑ j : O b, c i j * y q ^ j.val) (fun p => g p q)
  have cy (i : O a) : c i = 0 := recover (yin (a:=a) (h:=b)) (by simp [O]) (c i)
    (fun q => congrFun (cx q) i)
  exact ⟨_,hu,by simp [e,cy]⟩

#print axioms projected_clear
end
end Harborth.ThreeOdd47.Slot.Lim
