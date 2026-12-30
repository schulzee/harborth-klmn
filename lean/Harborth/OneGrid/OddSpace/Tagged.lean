import Harborth.OneGrid.OddSpace.LiftFrac
import Harborth.Count.Odd.Division
import Harborth.OneGrid.Systems.Mask
import Harborth.OddGrid.TransferDivide
import Harborth.OneGrid.OddSpace.Zero
import Harborth.OneGrid.OddSpace.LiftBuild

/-!
# One grid: the first space for an odd grid: Tagged
Paper: Section `sec:W1`, Proposition `prop:W1`.
Parts: TaggedBase, TaggedPos, TaggedLayer, Tagged, CorrectionDivideBase, CorrectionDivide. Last
result: `pivotB`.
-/

/-! ### TaggedBase -/
section
namespace Harborth.OddGrid.Slot.Lim.Tagged
open Module MvPolynomial
noncomputable section
variable {a b n : ℕ} {P Q R : Pred} {W : Submodule (K a b) (Poly a b)}
set_option maxHeartbeats 900000

def Pack (W : Submodule (K a b) (Poly a b)) (P : Pred) (n : ℕ) : Prop :=
  ∃ f : Fin n → Poly a b, LinearIndependent (K a b) f ∧ ∀ i, f i ∈ W ∧ f i ∈ span a b P

theorem pack {I : Type} [Fintype I] (f : I → Poly a b)
    (hf : LinearIndependent (K a b) f) (hw : ∀ i, f i ∈ W ∧ f i ∈ span a b P)
    (hc : Fintype.card I = n) : Pack W P n := by
  let e := (Fintype.equivFinOfCardEq hc).symm
  exact ⟨f ∘ e, hf.comp _ e.injective,fun i => hw (e i)⟩

theorem extend {m : ℕ} (h : Pack W P n) (f g : Fin m → Poly a b)
    (hg : LinearIndependent (K a b) g)
    (hw : ∀ i, f i ∈ W)
    (ht : ∀ i, g i ∈ span a b Q)
    (he : ∀ i, f i + g i ∈ span a b P)
    (hd : ∀ i j s t, P i j s t → Q i j s t → False)
    (hp : ∀ i j s t, P i j s t → R i j s t)
    (hq : ∀ i j s t, Q i j s t → R i j s t) :
    Pack W R (n+m) := by
  obtain ⟨u,hu,ku⟩ := h
  refine pack (Sum.elim u f) ?_ ?_ (by simp)
  · apply Fintype.linearIndependent_iff.mpr
    intro c eq
    rw [Fintype.sum_sum_type] at eq
    simp only [Sum.elim_inl,Sum.elim_inr,CharTwo.add_eq_zero] at eq
    have aux : (∑ i, c (.inr i) • g i) ∈ span a b P := by
      have l : (∑ i, c (.inr i) • (f i + g i)) ∈ span a b P := Submodule.sum_mem _
        (fun i _ => (span a b P).smul_mem (c (.inr i)) (he i))
      simp only [smul_add,Finset.sum_add_distrib,← eq] at l
      have k : (∑ i, c (.inl i) • u i) ∈ span a b P :=
        Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (ku i).2
      have e := Submodule.add_mem _ k l
      rwa [← add_assoc,CharTwo.add_self_eq_zero,zero_add] at e
    have z : (∑ i, c (.inr i) • g i) = 0 := by
      by_contra hn
      obtain ⟨d,hmem⟩ := support_nonempty.mpr hn
      have q : (∑ i, c (.inr i) • g i) ∈ span a b Q :=
        Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (ht i)
      exact hd _ _ _ _ (span_iff.mp aux _ hmem) (span_iff.mp q _ hmem)
    have r := Fintype.linearIndependent_iff.mp hg (fun i => c (.inr i)) z
    simp only [r,zero_smul,Finset.sum_const_zero] at eq
    exact Sum.rec (Fintype.linearIndependent_iff.mp hu (fun i => c (.inl i)) eq) r
  · rintro (i|i)
    · exact ⟨(ku i).1,span_mono hp (ku i).2⟩
    refine ⟨hw i,?_⟩
    have k := (span a b R).add_mem (span_mono hp (he i)) (span_mono hq (ht i))
    rwa [add_assoc,CharTwo.add_self_eq_zero,add_zero] at k

def initial (a b : ℕ) : Pred := fun x y s t => x < a ∧ y < b ∧ s < a ∧ t < b
def layer (a b i j : ℕ) : Pred := fun x y s t =>
  x ≤ a+j ∧ y < b+j ∧ s < a+i ∧ t ≤ b+i

theorem central_pack (h : central a b ≤ W) : Pack W (initial a b) (a^2*b^2) := by
  let I := Fin a × Fin b × Fin a × Fin b
  let f : I → Poly a b := fun p => mono p.1.val p.2.1.val p.2.2.1.val p.2.2.2.val
  refine pack f ?_ ?_ (by simp [I];ring)
  · let e : I → Fin 4 →₀ ℕ := fun p => expo p.1.val p.2.1.val p.2.2.1.val p.2.2.2.val
    have inj : Function.Injective e := by
      intro p q he
      have he' (i : Fin 4) := DFunLike.congr_fun he i
      have e0 := he' 0
      have e1 := he' 1
      have e2 := he' 2
      have e3 := he' 3
      simp [e,expo] at e0 e1 e2 e3
      exact Prod.ext (Fin.ext e0) (Prod.ext (Fin.ext e1) (Prod.ext (Fin.ext e2) (Fin.ext e3)))
    have eq : f = (basisMonomials (Fin 4) (K a b)) ∘ e := by
      funext p
      unfold f
      rw [mono_eq];rfl
    rw [eq]
    exact (basisMonomials _ _).linearIndependent.comp _ inj
  · intro i
    have p : f i ∈ span a b (initial a b) :=
      mono_mem ⟨i.1.isLt,i.2.1.isLt,i.2.2.1.isLt,i.2.2.2.isLt⟩
    exact ⟨h p,p⟩

theorem rev_li {I : Type} {f : I → Poly a b} (h : LinearIndependent (K a b) f) :
    LinearIndependent (K a b) (fun i => rev (f i)) :=
  h.map' (rename flip).toLinearMap (LinearMap.ker_eq_bot.mpr
    (show Function.Injective (rev (a:=a) (h:=b)) from Function.LeftInverse.injective rev_rev))

variable {G : B1 a b 1} {A B : Submodule (K a b) (Poly a b)}

def allGen (G : B1 a b 1) (A B : Submodule (K a b) (Poly a b)) :
    Submodule (K a b) (Poly a b) where
  carrier := {f | ∃ S T, GenA G A S ∧ GenB G B T ∧ f = S.r 0 + rev (T.r 0)}
  zero_mem' := ⟨_,_,.nil,.nil,by simp [nilTail,rev]⟩
  add_mem' := by
    rintro _ _ ⟨S,T,h,k,rfl⟩ ⟨U,V,i,j,rfl⟩
    exact ⟨_,_,.add h i,.add k j,by simp only [plus,rev,map_add];ac_rfl⟩
  smul_mem' := by
    rintro c _ ⟨S,T,h,k,rfl⟩
    exact ⟨_,_,.scale c h,.scale c k,by simp [scaleTail,rev,smul_add]⟩

theorem genA {S : Tail a b} (h : GenA G A S) : S.r 0 ∈ allGen G A B :=
  ⟨_,_,h,.nil,by simp [nilTail,rev]⟩

theorem genB {S : Tail a b} (h : GenB G B S) : rev (S.r 0) ∈ allGen G A B :=
  ⟨_,_,.nil,h,by simp [nilTail]⟩

theorem family {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (U : Submodule k V) [FiniteDimensional k U] :
    ∃ f : Fin (finrank k U) → V, LinearIndependent k f ∧ ∀ i, f i ∈ U :=
  ⟨_,(finBasis k U).linearIndependent.map' U.subtype
    (LinearMap.ker_eq_bot.mpr U.subtype_injective),fun i => (finBasis k U i).property⟩

theorem base (z : ZeroSpaces G A B) :
    Pack (allGen G A B) (layer a b 0 0)
      (a^2*b^2 + finrank (K a b) A + finrank (K a b) B) := by
  let := z.finA
  let := z.finB
  have hc : central a b ≤ allGen G A B := by
    intro p hp
    simpa [addHead,nilTail] using (genA (B:=B) (GenA.center (G:=G) (A:=A) hp))
  obtain ⟨u,hu,ku⟩ := family A
  obtain ⟨w,hw,kw⟩ := family B
  have l : Pack (allGen G A B) (fun x y s t => x < a ∧ y < b ∧ s < a ∧ t ≤ b)
      (a^2*b^2 + finrank (K a b) A) := by
    refine OddGrid.Slot.Lim.Tagged.extend (central_pack hc) u u
      hu
      ?_ (fun i => z.dimA (ku i)) ?_ ?_ ?_ ?_
    · intro i
      simpa [addHead,nilTail] using
        (genA (B:=B) (GenA.head (G:=G) (ku i)))
    · simp [CharTwo.add_self_eq_zero]
    all_goals try unfold initial
    all_goals intros; omega
  refine OddGrid.Slot.Lim.Tagged.extend (Q:=fun x y s t => x = a ∧ y < b ∧ s < a ∧ t < b)
    l (fun i => rev (w i)) _ (rev_li hw) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    simpa [addHead,nilTail] using
      (genB (A:=A) (GenB.head (G:=G) (kw i)))
  · intro i
    exact span_rev (z.dimB (kw i)) (by intros;omega)
  · simp [CharTwo.add_self_eq_zero]
  · intros;omega
  all_goals unfold layer; intros; omega

end
end Harborth.OddGrid.Slot.Lim.Tagged
end

/-! ### TaggedPos -/
section
namespace Harborth.OddGrid.Slot.Lim
open Finset Module MvPolynomial
noncomputable section
variable {a b j l m : ℕ}
set_option maxHeartbeats 1000000
namespace Tagged

theorem pick {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    (U : Submodule k V) [FiniteDimensional k U] {n : ℕ} (d : n ≤ finrank k U) :
    ∃ f : Fin n → V, LinearIndependent k f ∧ ∀ i, f i ∈ U := by
  obtain ⟨f,h,k⟩ := family U
  exact ⟨_,h.comp (Fin.castLE d) (Fin.castLE_injective d),fun i => k _⟩

theorem outside {I : Type} [Fintype I] {u : I → K a b}
    (z : I → Fin 4 →₀ ℕ) (hz : Function.Injective z)
    (ho : ∀ i, ¬inside a b (z i 0) (z i 1) (z i 2) (z i 3))
    {f : Poly a b}
    (he : f + ∑ i, u i • monomial (z i) 1 ∈ span a b (inside a b)) :
    (fun i => coeff (z i) f) = u := by
  classical
  funext i
  have e : coeff (z i) (f + ∑ k, u k • monomial (z k) 1) = 0 := by
    by_contra n
    exact ho i (span_iff.mp he _ (mem_support_iff.mpr n))
  rw [coeff_add,coeff_sum,CharTwo.add_eq_zero] at e
  simpa [coeff_smul,coeff_monomial,hz.eq_iff] using e

theorem recover {I J : Type} [Fintype I] (z : I → Fin 4 →₀ ℕ) (hz : Function.Injective z)
    (ho : ∀ i, ¬inside a b (z i 0) (z i 1) (z i 2) (z i 3))
    {u : J → I → K a b} (li : LinearIndependent (K a b) u)
    (g : Poly a b) (f : J → Poly a b)
    (he : ∀ j, g * f j + ∑ i, u j i • monomial (z i) 1 ∈ span a b (inside a b)) :
    LinearIndependent (K a b) f := by
  let read : Poly a b →ₗ[K a b] (I → K a b) :=
    (LinearMap.pi fun i => lcoeff (K a b) (z i)).comp (LinearMap.mulLeft (K a b) g)
  have eq : read ∘ f = u := funext fun j => outside z hz ho (he j)
  apply LinearIndependent.of_comp read
  rw [eq];exact li

theorem inj (s t : ℕ → ℕ)
    (h : ∀ i k, i ≤ a+b → k ≤ a+b → s i = s k → t i = t k → i = k) :
    Function.Injective (fun i : Index a b l m =>
      expo i.1.val i.2.1.val (s i.2.2.val) (t i.2.2.val)) := by
  intro p q e
  have he (i : Fin 4) := DFunLike.congr_fun e i
  have h0 := he 0
  have h1 := he 1
  have h2 := he 2
  have h3 := he 3
  simp [expo] at h0 h1 h2 h3
  exact Prod.ext (Fin.ext h0) (Prod.ext (Fin.ext h1)
    (Fin.ext (h _ _ (Nat.le_of_lt_succ p.2.2.isLt) (Nat.le_of_lt_succ q.2.2.isLt) h2 h3)))

variable (G : B1 a b 1)
theorem posA (A : BuildA G) (j : ℕ) :
    ∃ T : Fin (qA G 0 j) → Tail a b, ∀ _ : 1 ≤ j,
      (∀ i, Nonempty (PosA G j (T i))) ∧
      LinearIndependent (K a b) (fun i => (T i).e j) := by
  by_cases hj : 1 ≤ j
  · obtain ⟨u,li,hu⟩ := pick (limA G j) (dimA G j)
    have get (i : Fin (qA G 0 j)) : ∃ T : Tail a b, Nonempty (PosA G j T) ∧
        xi * T.e j + topA (u i) ∈ span a b (inside a b) := by
      have hja : j ≤ a := by
        by_contra! h
        have z : u i = 0 := by
          funext k
          have := k.1.isLt
          omega
        exact li.ne_zero i z
      exact A j hj hja _ (hu i)
    choose T p e using get
    refine ⟨T,fun _ => ⟨p,?_⟩⟩
    apply recover _ (inj (a:=a) (b:=b) (S a) (Tm a b) (by unfold S Tm;intros;omega)) _ li xi
    · intro i
      simpa only [topA,mono_eq] using e i
    · intro i
      simp [inside,expo,S,Tm]
      omega
  exact ⟨fun _ => nilTail a b,fun h => (hj h).elim⟩

theorem posB (A : BuildB G) (j : ℕ) :
    ∃ T : Fin (qB G 0 j) → Tail a b, ∀ _ : 1 ≤ j,
      (∀ i, Nonempty (PosB G j (T i))) ∧
      LinearIndependent (K a b) (fun i => (T i).e j) := by
  by_cases hj : 1 ≤ j
  · obtain ⟨u,li,hu⟩ := pick (limB G j) (dimB G j)
    have get (i : Fin (qB G 0 j)) : ∃ T : Tail a b, Nonempty (PosB G j T) ∧
        eta * T.e j + topB (u i) ∈ span a b (inside a b) := by
      have hja : j ≤ b := by
        by_contra! h
        have z : u i = 0 := by
          funext k
          have := k.2.1.isLt
          omega
        exact li.ne_zero i z
      exact A j hj hja _ (hu i)
    choose T p e using get
    refine ⟨T,fun _ => ⟨p,?_⟩⟩
    apply recover _ (inj (a:=a) (b:=b) (Tm b a) (S b) (by unfold S Tm;intros;omega)) _ li eta
    · intro i
      simpa only [topB,mono_eq] using e i
    · intro i
      simp [inside,expo,S,Tm]
      omega
  exact ⟨fun _ => nilTail a b,fun h => (hj h).elim⟩

end Tagged

end
end Harborth.OddGrid.Slot.Lim
end

/-! ### TaggedLayer -/
section
namespace Harborth.OddGrid.Slot.Lim.Tagged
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
  refine OddGrid.Slot.Lim.Tagged.extend (Q:=fun x y s t => layer a b (j+1) j x y s t ∧ (s = a+j ∨ t = b+j+1))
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
  refine OddGrid.Slot.Lim.Tagged.extend (Q:=fun x y s t => layer a b (j+1) (j+1) x y s t ∧ (x = a+j+1 ∨ y = b+j))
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

end
end Harborth.OddGrid.Slot.Lim.Tagged
end

/-! ### Tagged -/
section
namespace Harborth.OddGrid.Slot.Lim
open Module Tagged
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {A B : Submodule (K a b) (Poly a b)}

theorem tagged (F : PosFamilies G) (z : ZeroSpaces G A B)
    (gen : ∀ {S T}, GenA G A S → GenB G B T →
      Lift G ⟨S,T⟩ ∧ M G (wz * S.r 0 * T.r 0) = 0) :
    ∃ W, Nonempty (RawSpace G W) := by
  obtain ⟨f,li,mem⟩ := stages F z (min a b)
  let W := Submodule.span (K a b) (Set.range f)
  have inc : W ≤ allGen G A B := Submodule.span_le.mpr (by
    rintro _ ⟨i,rfl⟩
    exact (mem i).1)
  have rep (x : W) : ∃ S T, GenA G A S ∧ GenB G B T ∧ x.val = S.r 0 + rev (T.r 0) :=
    inc x.property
  choose S T h k r using rep
  refine ⟨W,⟨⟨?_,?_,fun i => ⟨S i,T i⟩,fun i => (gen (h i) (k i)).1,
    r,fun i j => (gen (h i) (k j)).2⟩⟩⟩
  · unfold W price
    rw [finrank_span_eq_card li,Fintype.card_fin]
    push_cast
    have := z.size
    omega
  · unfold W
    exact FiniteDimensional.span_of_finite _ (Set.finite_range f)

end
end Harborth.OddGrid.Slot.Lim
end

/-! ### CorrectionDivideBase -/
section
namespace Harborth.OddGrid.Slot.Lim
open Finset
noncomputable section
variable {a b i j k g h : ℕ} {G : B1 a b 1} {S T : Tail a b}
set_option maxHeartbeats 1200000

open Harborth.EvenGrid (recover)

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

end
end Harborth.OddGrid.Slot.Lim
end

/-! ### CorrectionDivide -/
section
namespace Harborth.OddGrid.Slot.Lim
open Finset
noncomputable section
variable {a b i j k g h : ℕ} {G : B1 a b 1} {S T : Tail a b}
set_option maxHeartbeats 1200000

def remA (i : O a) (j : O b) : Poly a b :=
  mono (i.val-a) j.val (min a i.val) b

theorem pivotA {X Y S : ℕ} (hy : Y+j < b)
    (h : (S < a ∧ X+j ≤ a) ∨ (S = a ∧ X ≤ a)) :
    ∃ U ∈ span a b (fun x y s t => y+j<b ∧ t=b ∧ s<a ∧ x+j<a),
      mono X Y S b = xi * U + mono (X+S-a) Y (min a (X+S)) b := by
  induction X generalizing S with
  | zero =>
    refine ⟨0,Submodule.zero_mem _,?_⟩
    rw [mul_zero,zero_add,zero_add,Nat.sub_eq_zero_of_le (by omega),min_eq_right (by omega)]
  | succ X ih =>
    by_cases e : S = a
    · subst S
      exact ⟨0,Submodule.zero_mem _,by rw [mul_zero,zero_add,Nat.add_sub_cancel,min_eq_left (by omega)]⟩
    obtain ⟨U,hu,z⟩ := ih (S:=S+1) (by omega)
    refine ⟨mono X Y S b + U,Submodule.add_mem _ (mono_mem (by omega)) hu,?_⟩
    rw [show X+1+S=X+(S+1) by omega,mul_add,add_assoc,←z]
    have step : (xi : Poly a b) * mono X Y S b =
        mono (X+1) Y S b + mono X Y (S+1) b := by
      simp only [xi,mono,pow_succ];ring
    rw [step,add_assoc,CharTwo.add_self_eq_zero,add_zero]

def remB (i : O a) (j : O b) : Poly a b :=
  mono i.val (j.val-b) a (min b j.val)

theorem pivotB {X Y S : ℕ} (hy : Y+j < a)
    (h : (S < b ∧ X+j ≤ b) ∨ (S = b ∧ X ≤ b)) :
    ∃ U ∈ span a b (fun x y s t => x+j<a ∧ s=a ∧ t<b ∧ y+j<b),
      mono Y X a S = eta * U + mono Y (X+S-b) a (min b (X+S)) := by
  induction X generalizing S with
  | zero =>
    refine ⟨0,Submodule.zero_mem _,?_⟩
    rw [mul_zero,zero_add,zero_add,Nat.sub_eq_zero_of_le (by omega),min_eq_right (by omega)]
  | succ X ih =>
    by_cases e : S = b
    · subst S
      exact ⟨0,Submodule.zero_mem _,by rw [mul_zero,zero_add,Nat.add_sub_cancel,min_eq_left (by omega)]⟩
    obtain ⟨U,hu,z⟩ := ih (S:=S+1) (by omega)
    refine ⟨mono Y X a S + U,Submodule.add_mem _ (mono_mem (by omega)) hu,?_⟩
    rw [show X+1+S=X+(S+1) by omega,mul_add,add_assoc,←z]
    have step : (eta : Poly a b) * mono Y X a S =
        mono Y (X+1) a S + mono Y X a (S+1) := by
      simp only [eta,mono,pow_succ];ring
    rw [step,add_assoc,CharTwo.add_self_eq_zero,add_zero]

end
end Harborth.OddGrid.Slot.Lim
end
