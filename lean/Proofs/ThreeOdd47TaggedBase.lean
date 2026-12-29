import ThreeOdd47Correction
namespace Harborth.ThreeOdd47.Slot.Lim.Tagged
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

#print axioms extend
#print axioms central_pack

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
    refine extend (central_pack hc) u u
      hu
      ?_ (fun i => z.dimA (ku i)) ?_ ?_ ?_ ?_
    · intro i
      simpa [addHead,nilTail] using
        (genA (B:=B) (GenA.head (G:=G) (ku i)))
    · simp [CharTwo.add_self_eq_zero]
    all_goals try unfold initial
    all_goals intros; omega
  refine extend (Q:=fun x y s t => x = a ∧ y < b ∧ s < a ∧ t < b)
    l (fun i => rev (w i)) _ (rev_li hw) ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    simpa [addHead,nilTail] using
      (genB (A:=A) (GenB.head (G:=G) (kw i)))
  · intro i
    exact span_rev (z.dimB (kw i)) (by intros;omega)
  · simp [CharTwo.add_self_eq_zero]
  · intros;omega
  all_goals unfold layer; intros; omega

#print axioms base
end
end Harborth.ThreeOdd47.Slot.Lim.Tagged
