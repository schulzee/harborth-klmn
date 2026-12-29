import TwoOdd47GridSystems
import ThreeOdd47TaggedLayer
namespace Harborth.TwoOdd47
open Finset Harborth.ThreeOdd47 Harborth.ThreeOdd47.Slot
open Harborth.ThreeOdd47.Slot.Lim (diagA diagB)
noncomputable section
variable {a b i j k g h : ℕ} {G : B1 a b 1} {S T : Tail a b}
set_option maxHeartbeats 1400000

open Harborth.ThreeOdd47.Slot.Lim (plus scaleTail)
open MvPolynomial
open Harborth.ThreeOdd47.Slot.Lim.Tagged (Pack shift_li shift lower rev_li extend central_pack)

def allGen (G : B1 a b 1) :
    Submodule (K a b) (Poly a b) where
  carrier := {f | ∃ S T, GenA G S ∧ GenB G T ∧ f = S.r 0 + rev (T.r 0)}
  zero_mem' := ⟨_,_,.nil,.nil,by simp [nilTail,rev]⟩
  add_mem' := by
    rintro _ _ ⟨S,T,h,k,rfl⟩ ⟨U,V,i,j,rfl⟩
    exact ⟨_,_,.add h i,.add k j,by simp only [plus,rev,map_add];ac_rfl⟩
  smul_mem' := by
    rintro c _ ⟨S,T,h,k,rfl⟩
    exact ⟨_,_,.scale c h,.scale c k,by simp [scaleTail,rev,smul_add]⟩

theorem genA {S : Tail a b} (h : GenA G S) : S.r 0 ∈ allGen G :=
  ⟨_,_,h,.nil,by simp [nilTail,rev]⟩

theorem genB {S : Tail a b} (h : GenB G S) : rev (S.r 0) ∈ allGen G :=
  ⟨_,_,.nil,h,by simp [nilTail]⟩


def layer (a b i j : ℕ) : Pred := fun x y s t => x < a+j ∧ y < b+j ∧ s < a+i ∧ t < b+i

def bump (T : Tail a b) (u : Fin 4) : Tail a b where
  e i := X u * T.e (i+1)
  r i := X u * T.r (i+1)
  recurs i := by rw [T.recurs (i+1)];ring
  finite := by
    obtain ⟨n,h⟩ := T.finite
    exact ⟨n,fun i hi => by rw [h _ (by omega),mul_zero]⟩

theorem bump_li {I : Type} {f : I → Poly a b} (j : ℕ) (u : Fin 4)
    (h : LinearIndependent (K a b) f) :
    LinearIndependent (K a b) (fun i => v^j * (X u * f i)) :=
  shift_li j (h.map' (LinearMap.mulLeft _ (X u)) (LinearMap.ker_eq_bot.mpr fun _ _ he =>
    mul_left_cancel₀ (X_ne_zero u) he))

variable {n : ℕ}

theorem PosA.lower (z : PosA G (j+1) T) (hm : 1 ≤ b) :
    (z.shift hm).r 0 + v^j * (X 2 * T.e (j+1)) ∈ span a b (layer a b j j) := by
  rw [z.shift_zero]
  apply Lim.Tagged.lower (T:=bump T 2)
  · simp [bump,z.high _ (show j+1+1 > j+1 by omega)]
  intro i hi
  apply Lim.Tagged.shift
    (P:=fun x y s t => x < a ∧ y < b ∧ s ≤ a ∧ t ≤ b)
  · change X 2 * T.e (i+1) ∈ _
    rw [show (X 2 : Poly a b) = mono 0 0 1 0 by simp [mono]]
    exact mono_span _ _ _ _ (z.kind (i+1)) (by unfold kindA;intros;omega)
  unfold layer;intros;omega

theorem PosA.highest (z : PosA G (j+1) T) :
    v^j * (X 2 * T.e (j+1)) ∈ span a b (fun x y s t =>
      layer a b (j+1) j x y s t ∧ (s = a+j ∨ t = b+j)) := by
  apply Lim.Tagged.shift
    (P:=fun x y s t => x < a ∧ y < b ∧ s ≤ a ∧ t ≤ b ∧ (s=a ∨ t=b))
  · rw [show (X 2 : Poly a b) = mono 0 0 1 0 by simp [mono]]
    exact mono_span _ _ _ _ (z.kind (j+1)) (by unfold kindA;intros;omega)
  unfold layer;intros;omega


theorem PosB.lower (z : PosB G (j+1) T) (hm : 1 ≤ a) :
    (z.shift hm).r 0 + v^j * (X 3 * T.e (j+1)) ∈ span a b (layer a b j j) := by
  rw [z.shift_zero]
  apply Lim.Tagged.lower (T:=bump T 3)
  · simp [bump,z.high _ (show j+1+1 > j+1 by omega)]
  intro i hi
  apply Lim.Tagged.shift
    (P:=fun x y s t => x < a ∧ y < b ∧ s ≤ a ∧ t ≤ b)
  · change X 3 * T.e (i+1) ∈ _
    rw [show (X 3 : Poly a b) = mono 0 0 0 1 by simp [mono]]
    exact mono_span _ _ _ _ (z.kind (i+1)) (by unfold kindB;intros;omega)
  unfold layer;intros;omega

theorem PosB.highest (z : PosB G (j+1) T) :
    v^j * (X 3 * T.e (j+1)) ∈ span a b (fun x y s t =>
      layer a b (j+1) j x y s t ∧ (s = a+j ∨ t = b+j)) := by
  apply Lim.Tagged.shift
    (P:=fun x y s t => x < a ∧ y < b ∧ s ≤ a ∧ t ≤ b ∧ (s=a ∨ t=b))
  · rw [show (X 3 : Poly a b) = mono 0 0 0 1 by simp [mono]]
    exact mono_span _ _ _ _ (z.kind (j+1)) (by unfold kindB;intros;omega)
  unfold layer;intros;omega

theorem addB (F : Families G) (hb : 1 ≤ b) (hj : j+1 ≤ min a b)
    (h : Pack (allGen G) (layer a b (j+1) j) n) :
    Pack (allGen G) (layer a b (j+1) (j+1)) (n+sigmaA G 0 (j+1)) := by
  let z := F.posA (j+1) (by omega) hj
  refine extend (Q:=fun x y s t => layer a b (j+1) j s t x y ∧ (x = a+j ∨ y = b+j))
    h (fun i => rev (((z i).shift hb).r 0)) _ (rev_li (bump_li j 2 (F.indA (j+1) (by omega) hj)))
    (fun i => genB (.pos (by omega : 1 ≤ j+1) hb (z i))) ?_ ?_ ?_ ?_ ?_
  · intro i
    exact span_rev (z i).highest (by intros; assumption)
  · intro i
    rw [rev,rev,←map_add]
    exact span_rev ((z i).lower hb) (by unfold layer;intros;omega)
  all_goals unfold layer;intros;omega

theorem addA (F : Families G) (ha : 1 ≤ a) (hj : j+1 ≤ min a b)
    (h : Pack (allGen G) (layer a b j j) n) :
    Pack (allGen G) (layer a b (j+1) j) (n+sigmaB G 0 (j+1)) := by
  let z := F.posB (j+1) (by omega) hj
  refine extend (Q:=fun x y s t => layer a b (j+1) j x y s t ∧ (s = a+j ∨ t = b+j))
    h (fun i => ((z i).shift ha).r 0) _ (bump_li j 3 (F.indB (j+1) (by omega) hj))
    (fun i => genA (.pos (by omega : 1 ≤ j+1) ha (z i))) (fun i => (z i).highest)
    (fun i => (z i).lower ha) ?_ ?_ ?_
  all_goals unfold layer;intros;omega

theorem stages (F : Families G) (ha : 1 ≤ a) (hb : 1 ≤ b) (n : ℕ) (hn : n ≤ min a b) :
    Pack (allGen G) (layer a b n n)
      (a^2*b^2 + ∑ i ∈ Finset.range n, (sigmaB G 0 (i+1) + sigmaA G 0 (i+1))) := by
  induction n with
  | zero =>
    have hc : central a b ≤ allGen G := by
      intro p hp
      simpa [addHead,nilTail] using (genA (GenA.center (G:=G) hp))
    rw [show layer a b 0 0 = Lim.Tagged.initial a b by rfl]
    simpa using central_pack hc
  | succ n ih =>
    rw [sum_range_succ,← Nat.add_assoc,← Nat.add_assoc]
    exact addB F hb hn (addA F ha hn (ih (by omega)))

#print axioms stages
end
end Harborth.TwoOdd47
