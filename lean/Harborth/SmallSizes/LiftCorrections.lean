import Harborth.OneGrid.OddSpace.Zero
import Harborth.OneGrid.OddSpace.LiftBuild
import Harborth.OneGrid.OddSpace.Tagged

/-!
# Small sizes: corrections of the lifts for positive half-sizes
The corrections and the interpolation of the lifts for an odd grid with half-sizes at least one.
Paper: Sections `sec:small` and `sec:W1`.
-/

namespace Harborth.OddGrid.Slot.Lim
open Finset
noncomputable section
variable {a b i j k g h : ℕ} {G : B1 a b 1} {S T : Tail a b}
set_option maxHeartbeats 1200000

open Matrix Module LinearMap

theorem replaceAPos (hb : 1 ≤ b) (u n s : ℕ) :
    ∃ D ∈ span a b (fun x y r t => x=u ∧ y ≤ b+1 ∧ r=s ∧ t<b),
      ∀ p q r, atPair (p,q) (r,q) D = x p ^ u * y q ^ n * x r ^ s := by
  obtain ⟨c,hc⟩ := powers (yin (a:=a) (h:=b)) n
  refine ⟨∑ i, c i • mono u (min i.val (b+1)) s (i.val-(b+1)),?_,?_⟩
  · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (mono_mem (by omega))
  intro p q r
  rw [map_sum,hc,mul_sum,sum_mul]
  apply sum_congr rfl
  intro i _
  simp only [map_smul,at_mono,smul_eq_mul]
  conv_rhs => rw [show i.val = min i.val (b+1)+(i.val-(b+1)) by omega,pow_add]
  ring

theorem replaceBPos (ha : 1 ≤ a) (u n t : ℕ) :
    ∃ D ∈ span a b (fun x y s r => y=u ∧ x ≤ a+1 ∧ r=t ∧ s<a),
      ∀ p q r, atPair (p,q) (p,r) D = x p ^ n * y q ^ u * y r ^ t := by
  obtain ⟨c,hc⟩ := powers (xin (a:=a) (h:=b)) n
  refine ⟨∑ i, c i • mono (min i.val (a+1)) u (i.val-(a+1)) t,?_,?_⟩
  · exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (mono_mem (by omega))
  intro p q r
  rw [map_sum,hc,sum_mul,sum_mul]
  apply sum_congr rfl
  intro i _
  simp only [map_smul,at_mono,smul_eq_mul]
  conv_rhs => rw [show i.val = min i.val (a+1)+(i.val-(a+1)) by omega,pow_add]
  ring

end
end Harborth.OddGrid.Slot.Lim

namespace Harborth.OddGrid.Slot.Lim
open Finset
noncomputable section
variable {a b i j k g h : ℕ} {G : B1 a b 1} {S T : Tail a b}
set_option maxHeartbeats 1200000

theorem PosA.secondPos (z : PosA G j T) (hj : 1 ≤ j) (hm : 1 ≤ b)
    (X Y S T' : ℕ) (hx : X < a+j) (hy : Y ≤ b+j) (hs : S < a) (ht : T' < b) :
    M G (wz * T.r j * mono X Y S T') = 0 := by
  have free (E : Poly a b) (he : E ∈ span a b (fun _ _ s t => s<a ∧ t<b)) :
      M G (xi * T.r j * E) = 0 := by
    rw [z.top,mul_assoc]
    apply free_target
    have h := span_mul (R:=fun _ _ s t => s+1 < 2*a ∧ t < 2*b)
      (z.kind j) he (by unfold kindA; intros;omega)
    exact span_mul xi_mem h (by intros; omega)
  let L : Poly a b := mono X (Y+1) S T'
  let H : Poly a b := mono X Y S (T'+1)
  obtain ⟨D,hD,e⟩ := replaceAPos (a:=a) (b:=b) hm X (Y+(T'+1)) S
  have diag : diagB (H-D) := by
    intro p q r
    rw [map_sub,e]
    unfold H
    rw [at_mono,pow_add]
    ring
  have lo : M G (xi * T.r j * L) = 0 := free L (mono_mem ⟨hs,ht⟩)
  have aux := free D (span_mono (by intros;omega) hD)
  have hi := z.test (j-j) (H-D) (Submodule.sub_mem _ (mono_mem (by unfold boxA;omega))
    (span_mono (by unfold boxA;intros;omega) hD)) diag
  rw [z.tail j le_rfl,mul_sub,map_sub,aux,sub_zero] at hi
  rw [show wz * T.r j * mono X Y S T' =
      xi * T.r j * L + xi * T.r j * H by simp only [wz,xi,L,H,mono,pow_succ];ring,
    map_add,lo,hi,add_zero]

theorem PosB.secondPos (z : PosB G j T) (hj : 1 ≤ j) (hm : 1 ≤ a)
    (X Y S T' : ℕ) (hx : X < b+j) (hy : Y ≤ a+j) (hs : S < b) (ht : T' < a) :
    M G (wz * T.r j * mono Y X T' S) = 0 := by
  have free (E : Poly a b) (he : E ∈ span a b (fun _ _ s t => s<a ∧ t<b)) :
      M G (eta * T.r j * E) = 0 := by
    rw [z.top,mul_assoc]
    apply free_target
    have h := span_mul (R:=fun _ _ s t => s < 2*a ∧ t+1 < 2*b)
      (z.kind j) he (by unfold kindB; intros;omega)
    exact span_mul eta_mem h (by intros; omega)
  let L : Poly a b := mono (Y+1) X T' S
  let H : Poly a b := mono Y X (T'+1) S
  obtain ⟨D,hD,e⟩ := replaceBPos (a:=a) (b:=b) hm X (Y+(T'+1)) S
  have diag : diagA (H-D) := by
    intro p q r
    rw [map_sub,e]
    unfold H
    rw [at_mono,pow_add]
    ring
  have lo : M G (eta * T.r j * L) = 0 := free L (mono_mem ⟨ht,hs⟩)
  have aux := free D (span_mono (by intros;omega) hD)
  have hi := z.test (j-j) (H-D) (Submodule.sub_mem _ (mono_mem (by unfold boxB;omega))
    (span_mono (by unfold boxB;intros;omega) hD)) diag
  rw [z.tail j le_rfl,mul_sub,map_sub,aux,sub_zero] at hi
  rw [show wz * T.r j * mono Y X T' S =
      eta * T.r j * L + eta * T.r j * H by simp only [wz,eta,L,H,mono,pow_succ];ring,
    map_add,lo,hi,add_zero]

theorem PosA.vanPos (z : PosA G j T) (hj : 1 ≤ j) (hm : 1 ≤ b) (i : ℕ)
    (E : Poly a b) (he : E ∈ span a b (testA a b i)) : M G (wz * T.r i * E) = 0 := by
  by_cases hi : j < i
  · rw [z.high _ hi]; simp
  apply Transfer.span_test he
  intro X Y S U h
  unfold testA at h
  by_cases hh : Y < b+j
  · have mem : eta * mono X Y S U ∈ span a b (boxA a b j) := by
      rw [show (eta : Poly a b) = mono 0 1 0 0 + mono 0 0 0 1 by simp [eta,mono],add_mul,mono_mul,mono_mul]
      exact Submodule.add_mem _ (mono_mem (by unfold boxA;omega)) (mono_mem (by unfold boxA;omega))
    have v := z.test (j-i) _ mem (by intro p q r; simp [atPair,eta,CharTwo.add_self_eq_zero])
    rw [z.tail i (by omega)] at v
    rw [← v];congr 1;change (xi * eta) * _ * _ = _;ring
  have eq : i = j := by omega
  subst i
  exact z.secondPos hj hm X Y S U (by omega) (by omega) (by omega) (by omega)

theorem PosB.vanPos (z : PosB G j T) (hj : 1 ≤ j) (hm : 1 ≤ a) (i : ℕ)
    (E : Poly a b) (he : E ∈ span a b (testB a b i)) : M G (wz * T.r i * E) = 0 := by
  by_cases hi : j < i
  · rw [z.high _ hi]; simp
  apply Transfer.span_test he
  intro X Y S U h
  unfold testB at h
  by_cases hh : X < a+j
  · have mem : xi * mono X Y S U ∈ span a b (boxB a b j) := by
      rw [show (xi : Poly a b) = mono 1 0 0 0 + mono 0 0 1 0 by simp [xi,mono],add_mul,mono_mul,mono_mul]
      exact Submodule.add_mem _ (mono_mem (by unfold boxB;omega)) (mono_mem (by unfold boxB;omega))
    have v := z.test (j-i) _ mem (by intro p q r; simp [atPair,xi,CharTwo.add_self_eq_zero])
    rw [z.tail i (by omega)] at v
    rw [← v];congr 1;change (xi * eta) * _ * _ = _;ring
  have eq : i = j := by omega
  subst i
  exact z.secondPos hj hm Y X U S (by omega) (by omega) (by omega) (by omega)

end
end Harborth.OddGrid.Slot.Lim

namespace Harborth.OddGrid.Slot.Lim
open Finset
noncomputable section
variable {a b i j k g h : ℕ} {G : B1 a b 1} {S T : Tail a b}
set_option maxHeartbeats 1200000

variable {A B : Submodule (K a b) (Poly a b)}

theorem GenA.vanPos (z : ZeroSpaces G A B) (hm : 1 ≤ b) (hs : GenA G A S)
    (i : ℕ) (E : Poly a b) (he : E ∈ span a b (testA a b i)) :
    M G (wz * S.r i * E) = 0 := by
  induction hs with
  | nil => simp [nilTail]
  | head hp =>
    simp only [addHead,nilTail,Pi.zero_apply,zero_add]
    split
    next hi => subst i; exact z.vanA _ hp _ he
    simp
  | center hp =>
    simp only [addHead,nilTail,Pi.zero_apply,zero_add]
    split
    · exact central_prod hp (span_mono (by unfold testA;intros;omega) he)
    simp
  | @pos j T hj w =>
    simp only [fixA,addHead]
    split
    · rw [mul_add,add_mul,map_add,w.vanPos hj hm i E he,zero_add,mul_assoc]
      apply pre_free
      exact span_mul (deltaA_mem T) he (by unfold cutPosA testA;intros;omega)
    exact w.vanPos hj hm i E he
  | add _ _ u v => simp only [plus,mul_add,add_mul,map_add,u,v,add_zero]
  | scale c _ u => simp only [scaleTail,mul_smul_comm,smul_mul_assoc,map_smul,u,smul_zero]

theorem GenB.vanPos (z : ZeroSpaces G A B) (hm : 1 ≤ a) (hs : GenB G B S)
    (i : ℕ) (E : Poly a b) (he : E ∈ span a b (testB a b i)) :
    M G (wz * S.r i * E) = 0 := by
  induction hs with
  | nil => simp [nilTail]
  | head hp =>
    simp only [addHead,nilTail,Pi.zero_apply,zero_add]
    split
    next hi => subst i; exact z.vanB _ hp _ he
    simp
  
  | @pos j T hj w =>
    simp only [fixB,addHead]
    split
    · rw [mul_add,add_mul,map_add,w.vanPos hj hm i E he,zero_add,mul_assoc]
      apply pre_free
      exact span_mul (deltaB_mem T) he (by unfold cutPosB testB;intros;omega)
    exact w.vanPos hj hm i E he
  | add _ _ u v => simp only [plus,mul_add,add_mul,map_add,u,v,add_zero]
  | scale c _ u => simp only [scaleTail,mul_smul_comm,smul_mul_assoc,map_smul,u,smul_zero]

end
end Harborth.OddGrid.Slot.Lim

namespace Harborth.OddGrid.Slot.Lim
open Finset
noncomputable section
variable {a b i j k g h : ℕ} {G : B1 a b 1} {S T : Tail a b}
set_option maxHeartbeats 1200000

variable {A B : Submodule (K a b) (Poly a b)}

theorem PosA.againstPos (z : ZeroSpaces G A B) (hm : 1 ≤ b) (w : PosA G j S) (hj : 1 ≤ j)
    (ht : GenB G B T) (hg : g ≤ i-1) (hh : h ≤ i) :
    M G (wz * mono g h 0 0 * S.r i * T.r 0) = 0 := by
  let L : Poly a b := mono g h 0 0
  have ordinary (E : Poly a b) (he : L * E ∈ span a b (testA a b i)) :
      M G (wz * L * S.r i * E) = 0 := by
    rw [← w.vanPos hj hm i _ he];congr 1;ring
  induction ht with
  | nil => simp [nilTail]
  | @head p hp =>
    simp only [addHead,nilTail,Pi.zero_apply,ite_true,zero_add]
    by_cases hi : i = 0
    · subst i
      have k := w.wide (L * p) (mono_span _ _ _ _ (z.dimB hp) (by intros;omega))
      rw [← k];congr 1;unfold L;ring
    exact ordinary _ (mono_span _ _ _ _ (z.dimB hp) (by unfold testA;intros;omega))
  
  | @pos k U hk u =>
    simp only [fixB,addHead,ite_true,mul_add,map_add,w.mixed u hj hk hg hh,zero_add]
    exact ordinary _ (mono_span _ _ _ _ (deltaB_mem U) (by unfold cutPosB testA;intros;omega))
  | add _ _ u v => simp only [plus,mul_add,map_add,u,v,add_zero]
  | scale c _ u => simp only [scaleTail,mul_smul_comm,map_smul,u,smul_zero]

theorem PosB.againstPos (z : ZeroSpaces G A B) (hm : 1 ≤ a) (w : PosB G j S) (hj : 1 ≤ j)
    (ht : GenA G A T) (hg : g ≤ i-1) (hh : h ≤ i) :
    M G (wz * mono h g 0 0 * S.r i * T.r 0) = 0 := by
  let L : Poly a b := mono h g 0 0
  have ordinary (E : Poly a b) (he : L * E ∈ span a b (testB a b i)) :
      M G (wz * L * S.r i * E) = 0 := by
    rw [← w.vanPos hj hm i _ he];congr 1;ring
  induction ht with
  | nil => simp [nilTail]
  | @head p hp =>
    simp only [addHead,nilTail,Pi.zero_apply,ite_true,zero_add]
    by_cases hi : i = 0
    · subst i
      have k := w.wide (L * p) (mono_span _ _ _ _ (z.dimA hp) (by intros;omega))
      rw [← k];congr 1;unfold L;ring
    exact ordinary _ (mono_span _ _ _ _ (z.dimA hp) (by unfold testB;intros;omega))
  | @center p hp =>
    simp only [addHead,nilTail,Pi.zero_apply,ite_true,zero_add]
    exact ordinary _ (mono_span _ _ _ _ hp (by unfold testB;intros;omega))
  | @pos k U hk u =>
    simp only [fixA,addHead,ite_true,mul_add,map_add,w.mixed u hj hk hg hh,zero_add]
    exact ordinary _ (mono_span _ _ _ _ (deltaA_mem U) (by unfold cutPosA testB;intros;omega))
  | add _ _ u v => simp only [plus,mul_add,map_add,u,v,add_zero]
  | scale c _ u => simp only [scaleTail,mul_smul_comm,map_smul,u,smul_zero]

theorem GenA.positivePos (z : ZeroSpaces G A B) (hm : 1 ≤ b) (hs : GenA G A S)
    (ht : GenB G B T) (hg : g < i) (hh : h ≤ i) :
    M G (wz * mono g h 0 0 * S.r i * T.r 0) = 0 := by
  have hi : 0 < i := by omega
  induction hs with
  | nil => simp [nilTail]
  | head hp => simp [addHead,nilTail,hi.ne']
  | center hp => simp [addHead,nilTail,hi.ne']
  | pos hj w =>
    rw [fixA_high _ _ hi]
    exact w.againstPos z hm hj ht (by omega) hh
  | add _ _ u v => simp only [plus,mul_add,add_mul,map_add,u,v,add_zero]
  | scale c _ u => simp only [scaleTail,mul_smul_comm,smul_mul_assoc,map_smul,u,smul_zero]

theorem GenB.positivePos (z : ZeroSpaces G A B) (hm : 1 ≤ a) (hs : GenB G B S)
    (ht : GenA G A T) (hg : g < i) (hh : h ≤ i) :
    M G (wz * mono h g 0 0 * S.r i * T.r 0) = 0 := by
  have hi : 0 < i := by omega
  induction hs with
  | nil => simp [nilTail]
  | head hp => simp [addHead,nilTail,hi.ne']
  
  | pos hj w =>
    rw [fixB_high _ _ hi]
    exact w.againstPos z hm hj ht (by omega) hh
  | add _ _ u v => simp only [plus,mul_add,add_mul,map_add,u,v,add_zero]
  | scale c _ u => simp only [scaleTail,mul_smul_comm,smul_mul_assoc,map_smul,u,smul_zero]

theorem GenA.against_posPos (z : ZeroSpaces G A B) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hs : GenA G A S) (w : PosB G j T) (hj : 1 ≤ j) :
    M G (wz * S.r 0 * (fixB a b T).r 0) = 0 := by
  have p := w.againstPos z ha hj hs (i:=0) (g:=0) (h:=0) (by omega) le_rfl
  rw [show (mono 0 0 0 0 : Poly a b) = 1 by simp [mono],mul_one] at p
  simp only [fixB,addHead,ite_true,mul_add,map_add]
  rw [hs.vanPos z hb 0 _ (span_mono (by unfold cutPosB testA;intros;omega) (deltaB_mem T)),add_zero]
  rw [←p];congr 1;ring

theorem GenB.against_posPos (z : ZeroSpaces G A B) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hs : GenB G B S) (w : PosA G j T) (hj : 1 ≤ j) :
    M G (wz * S.r 0 * (fixA a b T).r 0) = 0 := by
  have p := w.againstPos z hb hj hs (i:=0) (g:=0) (h:=0) (by omega) le_rfl
  rw [show (mono 0 0 0 0 : Poly a b) = 1 by simp [mono],mul_one] at p
  simp only [fixA,addHead,ite_true,mul_add,map_add]
  rw [hs.vanPos z ha 0 _ (span_mono (by unfold cutPosA testB;intros;omega) (deltaA_mem T)),add_zero]
  rw [←p];congr 1;ring

end
end Harborth.OddGrid.Slot.Lim

namespace Harborth.OddGrid.Slot.Lim
open Finset
noncomputable section
variable {a b i j k g h : ℕ} {G : B1 a b 1} {S T : Tail a b}
set_option maxHeartbeats 1200000

variable {A B : Submodule (K a b) (Poly a b)}

theorem gen_zeroPos (z : ZeroSpaces G A B) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (s : GenA G A S) (t : GenB G B T) : M G (wz * S.r 0 * T.r 0) = 0 := by
  induction s with
  | nil => simp [nilTail]
  | @head p hp =>
    induction t with
    | nil => simp [nilTail]
    | head hq => simp only [addHead,nilTail,Pi.zero_apply,ite_true,zero_add]; exact z.mixed _ hp _ hq
    | pos hj w => exact GenA.against_posPos z ha hb (.head hp) w hj
    | add _ _ u v => simp only [plus,mul_add,map_add,u,v,add_zero]
    | scale c _ u => simp only [scaleTail,mul_smul_comm,map_smul,u,smul_zero]
  | @center p hp =>
    simp only [addHead,nilTail,Pi.zero_apply,ite_true,zero_add]
    rw [← t.vanPos z ha 0 p (span_mono (by unfold testB;intros;omega) hp)]
    congr 1;ring
  | pos hj w =>
    rw [← t.against_posPos z ha hb w hj]
    congr 1;ring
  | add _ _ u v => simp only [plus,mul_add,add_mul,map_add,u,v,add_zero]
  | scale c _ u => simp only [scaleTail,mul_smul_comm,smul_mul_assoc,map_smul,u,smul_zero]

theorem gen_liftPos (z : ZeroSpaces G A B) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (s : GenA G A S) (t : GenB G B T) :
    Lift G ⟨S,T⟩ ∧ M G (wz * S.r 0 * T.r 0) = 0 :=
  ⟨⟨s.dim z,t.dim z,s.vanPos z hb,t.vanPos z ha,
    fun _ _ _ hg hh => s.positivePos z hb t hg hh,
    fun _ _ _ hg hh => t.positivePos z ha s hg hh⟩,gen_zeroPos z ha hb s t⟩

end
end Harborth.OddGrid.Slot.Lim
