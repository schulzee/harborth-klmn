import TwoOdd47GridPair
import ThreeOdd47Correction
namespace Harborth.TwoOdd47
open Finset Harborth.ThreeOdd47 Harborth.ThreeOdd47.Slot
open Harborth.ThreeOdd47.Slot.Lim (diagA diagB)
noncomputable section
variable {a b i j k g h : ℕ} {G : B1 a b 1} {S T : Tail a b}
set_option maxHeartbeats 1400000

open Harborth.ThreeOdd47.Slot.Lim (plus scaleTail)

inductive GenA (G : B1 a b 1) : Tail a b → Prop
  | nil : GenA G (nilTail a b)
  | center {p} (hp : p ∈ central a b) : GenA G (addHead (nilTail a b) p)
  | pos {j : ℕ} {T : Tail a b} (hj : 1 ≤ j) (hm : 1 ≤ a) (z : PosB G j T) : GenA G (z.shift hm)
  | add {S T : Tail a b} (hs : GenA G S) (ht : GenA G T) : GenA G (plus S T)
  | scale (c : K a b) {T : Tail a b} (ht : GenA G T) : GenA G (scaleTail c T)

theorem GenA.dim (z : GenA G T) (i : ℕ) :
    T.e i ∈ span a b (shapeA a b i) := by
  induction z with
  | nil => exact Submodule.zero_mem _
  | center hp =>
    simp only [addHead,nilTail,Pi.zero_apply,zero_add]
    split
    · exact span_mono (by unfold shapeA; intros; omega) hp
    exact Submodule.zero_mem _
  | pos _ hm w => exact w.shape hm i
  | add _ _ u v => exact Submodule.add_mem _ u v
  | scale c _ u => exact Submodule.smul_mem _ c u

theorem GenA.van (z : GenA G T) (i : ℕ) (E : Poly a b) (he : E ∈ span a b (testA a b i)) :
    M G (wz * T.r i * E) = 0 := by
  induction z with
  | nil => simp [nilTail]
  | center hp =>
    simp only [addHead,nilTail,Pi.zero_apply,zero_add]
    split
    · exact central_prod hp (span_mono (by unfold testA;intros;omega) he)
    simp
  | pos hj hm w => exact w.van hm hj i E he
  | add _ _ u v => simp only [plus,mul_add,add_mul,map_add,u,v,add_zero]
  | scale c _ u => simp only [scaleTail,mul_smul_comm,smul_mul_assoc,map_smul,u,smul_zero]


inductive GenB (G : B1 a b 1) : Tail a b → Prop
  | nil : GenB G (nilTail a b)
  
  | pos {j : ℕ} {T : Tail a b} (hj : 1 ≤ j) (hm : 1 ≤ b) (z : PosA G j T) : GenB G (z.shift hm)
  | add {S T : Tail a b} (hs : GenB G S) (ht : GenB G T) : GenB G (plus S T)
  | scale (c : K a b) {T : Tail a b} (ht : GenB G T) : GenB G (scaleTail c T)

theorem GenB.dim (z : GenB G T) (i : ℕ) :
    T.e i ∈ span a b (shapeB a b i) := by
  induction z with
  | nil => exact Submodule.zero_mem _
  
  | pos _ hm w => exact w.shape hm i
  | add _ _ u v => exact Submodule.add_mem _ u v
  | scale c _ u => exact Submodule.smul_mem _ c u

theorem GenB.van (z : GenB G T) (i : ℕ) (E : Poly a b) (he : E ∈ span a b (testB a b i)) :
    M G (wz * T.r i * E) = 0 := by
  induction z with
  | nil => simp [nilTail]
  
  | pos hj hm w => exact w.van hm hj i E he
  | add _ _ u v => simp only [plus,mul_add,add_mul,map_add,u,v,add_zero]
  | scale c _ u => simp only [scaleTail,mul_smul_comm,smul_mul_assoc,map_smul,u,smul_zero]

theorem GenA.mix (s : GenA G S) (t : GenB G T) (hg : g ≤ i-1) (hh : h ≤ i) :
    M G (wz * mono g h 0 0 * S.r i * T.r 0) = 0 := by
  induction s with
  | nil => simp [nilTail]
  | @center p hp =>
    simp only [addHead,nilTail,Pi.zero_apply,zero_add]
    split
    next hi =>
      subst i
      obtain rfl : g=0 := by omega
      obtain rfl : h=0 := by omega
      rw [show (mono 0 0 0 0 : Poly a b) = 1 by simp [mono],mul_one,
        ← t.van 0 p (span_mono (by unfold testB;intros;omega) hp)]
      congr 1;ring
    simp
  | pos hj hm z =>
    induction t with
    | nil => simp [nilTail]
    
    | pos hk hc w => exact z.pair w hm hc hj hk hg hh
    | add _ _ u v => simp only [plus,mul_add,map_add,u,v,add_zero]
    | scale c _ u => simp only [scaleTail,mul_smul_comm,map_smul,u,smul_zero]
  | add _ _ u v => simp only [plus,mul_add,add_mul,map_add,u,v,add_zero]
  | scale c _ u => simp only [scaleTail,mul_smul_comm,smul_mul_assoc,map_smul,u,smul_zero]


theorem GenB.mix (s : GenB G S) (t : GenA G T) (hg : g ≤ i-1) (hh : h ≤ i) :
    M G (wz * mono h g 0 0 * S.r i * T.r 0) = 0 := by
  induction s with
  | nil => simp [nilTail]
  
  | pos hj hm z =>
    induction t with
    | nil => simp [nilTail]
    | @center p hp =>
      simp only [addHead,nilTail,Pi.zero_apply,ite_true,zero_add]
      have u := z.van hm hj i (mono h g 0 0 * p)
        (mono_span _ _ _ _ hp (by unfold testB;intros;omega))
      rw [←u];congr 1;ring
    | pos hk hc w => exact z.pair w hm hc hj hk hg hh
    | add _ _ u v => simp only [plus,mul_add,map_add,u,v,add_zero]
    | scale c _ u => simp only [scaleTail,mul_smul_comm,map_smul,u,smul_zero]
  | add _ _ u v => simp only [plus,mul_add,add_mul,map_add,u,v,add_zero]
  | scale c _ u => simp only [scaleTail,mul_smul_comm,smul_mul_assoc,map_smul,u,smul_zero]

theorem gen_lift (s : GenA G S) (t : GenB G T) :
    Lift G ⟨S,T⟩ ∧ M G (wz * S.r 0 * T.r 0) = 0 := by
  refine ⟨⟨s.dim,t.dim,s.van,t.van,fun _ _ _ hg hh => s.mix t (by omega) hh,
    fun _ _ _ hg hh => t.mix s (by omega) hh⟩,?_⟩
  have h := s.mix t (i:=0) (g:=0) (h:=0) le_rfl le_rfl
  rwa [show (mono 0 0 0 0 : Poly a b)=1 by simp [mono],mul_one] at h

#print axioms gen_lift

end
end Harborth.TwoOdd47
