import ThreeOdd47CorrectionProduct
namespace Harborth.ThreeOdd47.Slot.Lim
open Finset
noncomputable section
variable {a b i j k g h : ℕ} {G : B1 a b 1} {S T : Tail a b}
set_option maxHeartbeats 1200000

variable {A B : Submodule (K a b) (Poly a b)}

theorem gen_zero (z : ZeroSpaces G A B) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (s : GenA G A S) (t : GenB G B T) : M G (wz * S.r 0 * T.r 0) = 0 := by
  induction s with
  | nil => simp [nilTail]
  | @head p hp =>
    induction t with
    | nil => simp [nilTail]
    | head hq => simp only [addHead,nilTail,Pi.zero_apply,ite_true,zero_add]; exact z.mixed _ hp _ hq
    | pos hj w => exact GenA.against_pos z ha hb (.head hp) w hj
    | add _ _ u v => simp only [plus,mul_add,map_add,u,v,add_zero]
    | scale c _ u => simp only [scaleTail,mul_smul_comm,map_smul,u,smul_zero]
  | @center p hp =>
    simp only [addHead,nilTail,Pi.zero_apply,ite_true,zero_add]
    rw [← t.van z ha 0 p (span_mono (by unfold testB;intros;omega) hp)]
    congr 1;ring
  | pos hj w =>
    rw [← t.against_pos z ha hb w hj]
    congr 1;ring
  | add _ _ u v => simp only [plus,mul_add,add_mul,map_add,u,v,add_zero]
  | scale c _ u => simp only [scaleTail,mul_smul_comm,smul_mul_assoc,map_smul,u,smul_zero]

theorem gen_lift (z : ZeroSpaces G A B) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (s : GenA G A S) (t : GenB G B T) :
    Lift G ⟨S,T⟩ ∧ M G (wz * S.r 0 * T.r 0) = 0 :=
  ⟨⟨s.dim z,t.dim z,s.van z hb,t.van z ha,
    fun _ _ _ hg hh => s.positive z hb t hg hh,
    fun _ _ _ hg hh => t.positive z ha s hg hh⟩,gen_zero z ha hb s t⟩

#print axioms gen_lift
end
end Harborth.ThreeOdd47.Slot.Lim
