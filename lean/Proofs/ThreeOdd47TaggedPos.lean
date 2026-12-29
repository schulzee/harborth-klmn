import ThreeOdd47LiftGoal
import ThreeOdd47LiftDim
import ThreeOdd47TaggedBase

/-! R96 Lemma 7.2. Read the coefficients outside the interior to recover
the original independent leading vectors from the top tails. -/
namespace Harborth.ThreeOdd47.Slot.Lim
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

#print axioms recover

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

theorem posFamilies (G : B1 a b 1) (_ha : 2 ≤ a) (_hb : 2 ≤ b)
    (A : BuildA G) (B : BuildB G) : Nonempty (PosFamilies G) := by
  choose U hu using Tagged.posA G A
  choose V hv using Tagged.posB G B
  exact ⟨⟨U,V,fun j h i => Classical.choice ((hu j h).1 i),fun j h i =>
    Classical.choice ((hv j h).1 i),fun j h => (hu j h).2,fun j h => (hv j h).2⟩⟩

#print axioms posFamilies
end
end Harborth.ThreeOdd47.Slot.Lim
