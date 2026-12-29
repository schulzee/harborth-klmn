import ThreeOdd47TaggedBase
namespace Harborth.ThreeOdd47.Slot.Lim.Tagged
open Module MvPolynomial
noncomputable section
variable {a b n j : ℕ} {P Q : Pred} {G : B1 a b 1} {T : Tail a b}
variable {A B : Submodule (K a b) (Poly a b)}
set_option maxHeartbeats 900000

theorem shift {f : Poly a b} (i : ℕ) (h : f ∈ span a b P)
    (k : ∀ x y s t, P x y s t → Q x y (i+s) (i+t)) :
    v^i * f ∈ span a b Q := by
  rw [show (v : Poly a b)^i = mono 0 0 i i by simp [v,mono,mul_pow]]
  apply span_map (LinearMap.mulLeft (K a b) (mono 0 0 i i)) h
  intro x y s t p
  change mono 0 0 i i * mono x y s t ∈ _
  rw [mono_mul,zero_add,zero_add]
  exact mono_mem (k _ _ _ _ p)

theorem shift_li {I : Type} {f : I → Poly a b} (j : ℕ) (h : LinearIndependent (K a b) f) :
    LinearIndependent (K a b) (fun i => v^j * f i) :=
  h.map' (LinearMap.mulLeft _ (v^j)) (LinearMap.ker_eq_bot.mpr fun _ _ he =>
    mul_left_cancel₀ (pow_ne_zero j (show (v : Poly a b) ≠ 0 from
      mul_ne_zero (X_ne_zero _) (X_ne_zero _))) he)

theorem lower (high : T.r (j+1) = 0)
    (small : ∀ i < j, v^i * T.e i ∈ span a b P) :
    T.r 0 + v^j * T.e j ∈ span a b P := by
  have aux (i : ℕ) (hi : i ≤ j) :
      T.r 0 + v^i * T.r i ∈ span a b P := by
    induction i with
    | zero => simp [CharTwo.add_self_eq_zero]
    | succ i ih =>
      have h := ih (by omega)
      rw [T.recurs i,mul_add,← mul_assoc,← pow_succ,add_left_comm] at h
      have e := Submodule.add_mem _ (small i hi) h
      rwa [← add_assoc,CharTwo.add_self_eq_zero,zero_add] at e
  have e := aux j le_rfl
  simpa only [T.recurs j,high,mul_zero,add_zero] using e

theorem addA (F : PosFamilies G) (j : ℕ) (h : Pack (allGen G A B) (layer a b j j) n) :
    Pack (allGen G A B) (layer a b (j+1) j) (n+qA G 0 (j+1)) := by
  let U := F.A (j+1)
  refine extend (Q:=fun x y s t => layer a b (j+1) j x y s t ∧ (s = a+j ∨ t = b+j+1))
    h (fun i => (fixA a b (U i)).r 0) _ (shift_li (j+1) (F.indA (j+1) (by omega))) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    exact genA (.pos (by omega : 1 ≤ j+1) (F.posA (j+1) (by omega) i))
  · intro i
    apply shift (j+1) ((F.posA (j+1) (by omega) i).kind (j+1))
    unfold layer kindA;intros;omega
  · intro i
    have p : PosA G (j+1) (U i) := F.posA (j+1) (by omega) i
    have l : (U i).r 0 + v^(j+1)*(U i).e (j+1) ∈ span a b (layer a b j j) := by
      apply lower (p.high _ (by omega))
      intro k hk
      apply shift _ (p.kind k)
      unfold layer kindA;intros;omega
    change (fixA a b (U i)).r 0 + v^(j+1)*(U i).e (j+1) ∈ _
    simp only [fixA,addHead,if_true]
    rw [add_right_comm]
    exact Submodule.add_mem _ l (span_mono (by unfold cutPosA layer;intros;omega) (deltaA_mem _))
  · unfold layer;intros;omega
  · unfold layer;intros;omega
  exact fun _ _ _ _ h => h.1

theorem addB (F : PosFamilies G) (j : ℕ) (h : Pack (allGen G A B) (layer a b (j+1) j) n) :
    Pack (allGen G A B) (layer a b (j+1) (j+1)) (n+qB G 0 (j+1)) := by
  let U := F.B (j+1)
  refine extend (Q:=fun x y s t => layer a b (j+1) (j+1) x y s t ∧ (x = a+j+1 ∨ y = b+j))
    h (fun i => rev ((fixB a b (U i)).r 0)) _ (rev_li (shift_li (j+1) (F.indB (j+1) (by omega)))) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    exact genB (.pos (by omega : 1 ≤ j+1) (F.posB (j+1) (by omega) i))
  · intro i
    apply span_rev (P:=fun x y s t => layer a b (j+1) (j+1) s t x y ∧ (s = a+j+1 ∨ t = b+j)) _ (fun _ _ _ _ p => p)
    apply shift (j+1) ((F.posB (j+1) (by omega) i).kind (j+1))
    unfold layer kindB;intros;omega
  · intro i
    have p : PosB G (j+1) (U i) := F.posB (j+1) (by omega) i
    let R : Pred := fun x y s t => layer a b (j+1) j s t x y
    have l : (U i).r 0 + v^(j+1)*(U i).e (j+1) ∈ span a b R := by
      apply lower (p.high _ (by omega))
      intro k hk
      apply shift _ (p.kind k)
      unfold R layer kindB;intros;omega
    change rev ((fixB a b (U i)).r 0) + rev (v^(j+1)*(U i).e (j+1)) ∈ _
    rw [rev,rev,← map_add]
    apply span_rev (P:=R) _ (fun _ _ _ _ p => p)
    simp only [fixB,addHead,if_true]
    rw [add_right_comm]
    exact Submodule.add_mem _ l (span_mono (by unfold cutPosB R layer;intros;omega) (deltaB_mem _))
  · unfold layer;intros;omega
  · unfold layer;intros;omega
  exact fun _ _ _ _ h => h.1

theorem stages (F : PosFamilies G) (z : ZeroSpaces G A B) (n : ℕ) :
    Pack (allGen G A B) (layer a b n n)
      (a^2*b^2 + finrank (K a b) A + finrank (K a b) B +
        ∑ i ∈ Finset.range n, r G 0 (i+1)) := by
  induction n with
  | zero => simpa using base z
  | succ n ih =>
    rw [Finset.sum_range_succ,r,← Nat.add_assoc,← Nat.add_assoc]
    exact addB F n (addA F n ih)

#print axioms stages
end
end Harborth.ThreeOdd47.Slot.Lim.Tagged
