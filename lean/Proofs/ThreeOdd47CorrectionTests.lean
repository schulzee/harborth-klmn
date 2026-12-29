import ThreeOdd47CorrectionInterpolate
namespace Harborth.ThreeOdd47.Slot.Lim
open Finset
noncomputable section
variable {a b i j k g h : ℕ} {G : B1 a b 1} {S T : Tail a b}
set_option maxHeartbeats 1200000


theorem PosA.top (z : PosA G j T) : T.r j = T.e j := by
  rw [T.recurs j,z.high _ (by omega),mul_zero,add_zero]

theorem PosA.second (z : PosA G j T) (hj : 1 ≤ j) (hm : 2 ≤ b)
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
  obtain ⟨D,hD,e⟩ := replaceA (a:=a) (b:=b) hm X (Y+(T'+1)) S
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
      xi * T.r j * L + xi * T.r j * H by simp only [wz,xi,eta,L,H,mono,pow_succ];ring,
    map_add,lo,hi,add_zero]

theorem PosA.van (z : PosA G j T) (hj : 1 ≤ j) (hm : 2 ≤ b) (i : ℕ)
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
  exact z.second hj hm X Y S U (by omega) (by omega) (by omega) (by omega)

#print axioms PosA.van


theorem PosB.top (z : PosB G j T) : T.r j = T.e j := by
  rw [T.recurs j,z.high _ (by omega),mul_zero,add_zero]

theorem PosB.second (z : PosB G j T) (hj : 1 ≤ j) (hm : 2 ≤ a)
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
  obtain ⟨D,hD,e⟩ := replaceB (a:=a) (b:=b) hm X (Y+(T'+1)) S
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
      eta * T.r j * L + eta * T.r j * H by simp only [wz,xi,eta,L,H,mono,pow_succ];ring,
    map_add,lo,hi,add_zero]

theorem PosB.van (z : PosB G j T) (hj : 1 ≤ j) (hm : 2 ≤ a) (i : ℕ)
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
  exact z.second hj hm Y X U S (by omega) (by omega) (by omega) (by omega)

#print axioms PosB.van

end
end Harborth.ThreeOdd47.Slot.Lim
