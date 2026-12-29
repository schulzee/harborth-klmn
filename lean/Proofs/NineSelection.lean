import NineQuot
import EightAcross
import NineLocal
/-! Greedy matching with a budget on disjoint injective sets. -/
namespace Harborth.EvenStage.Nine
open Finset
noncomputable section
variable {K : Type} [Field K] {X Y : Type} [Zero X]
set_option maxHeartbeats 1000000

def Forbid (T : Fin 10 → X → Y) (S : Finset (Fin 10)) (n : ℕ) :=
  ∀ B : Fin n → Finset (Fin 10), (∀ i, B i ⊆ S) →
    (∀ i j a, a ∈ B i → a ∈ B j → i = j) →
    (∀ i, (B i).Nonempty) →
    (∀ i, ∀ v, (∀ a ∈ B i, ∀ b ∈ B i, T a v = T b v) → v = (0 : X)) → False

lemma shrink {T : Fin 10 → X → Y} {S : Finset (Fin 10)} {n : ℕ}
    (f : Forbid T S (n+1)) {a b} (ha : a ∈ S) (hb : b ∈ S)
    (e : ∀ v, T a v = T b v → v = 0) : Forbid T (S \ {a,b}) n := by
  intro B sub dis pos inj
  let C : Fin (n+1) → Finset (Fin 10) := Fin.cons {a,b} B
  have ne (i) (x) (hx : x ∈ B i) : x ∉ ({a,b} : Finset (Fin 10)) :=
    (mem_sdiff.mp (sub i hx)).2
  apply f C
  · intro i
    cases i using Fin.cases with
    | zero => simpa [C] using (show ({a,b} : Finset _) ⊆ S from insert_subset ha (singleton_subset_iff.mpr hb))
    | succ i => simpa [C] using Subset.trans (sub i) sdiff_subset
  · intro i j x
    cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [C,Fin.cons_zero,Fin.cons_succ]
    · exact fun _ _ => trivial
    · exact fun hx hy => (ne _ x hy hx).elim
    · exact fun hx hy => (ne _ x hx hy).elim
    exact fun hx hy => congrArg Fin.succ (dis _ _ x hx hy)
  · intro i
    cases i using Fin.cases with
    | zero => simp [C]
    | succ i => simpa [C] using pos i
  · intro i v
    cases i using Fin.cases with
    | zero => exact fun h => e v (h a (by simp [C]) b (by simp [C]))
    | succ i => simpa [C] using inj i v

theorem choose_unmatched [Nontrivial X] (T : Fin 10 → X → Y) (S : Finset (Fin 10)) (n : ℕ)
    (card : S.card = 4+2*n) (f : Forbid T S n) :
    ∃ U : Finset (Fin 10), (U.card = 6 ∨ U.card = 8 ∨ U.card = 10) ∧
      Forbid T U ((U.card-4)/2) ∧ ∀ a ∈ U, ∀ b ∈ U, ∃ v ≠ 0, T a v = T b v := by
  induction n generalizing S with
  | zero =>
    exact (f Fin.elim0 (fun i => Fin.elim0 i) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)
      (fun i => Fin.elim0 i)).elim
  | succ n ih =>
    by_cases h : ∃ a ∈ S, ∃ b ∈ S, ∀ v, T a v = T b v → v = 0
    · obtain ⟨a,ha,b,hb,e⟩ := h
      have ne : a ≠ b := by
        rintro rfl
        obtain ⟨v,nv⟩ := exists_ne (0:X)
        exact nv (e v rfl)
      refine ih (S \ {a,b}) ?_ (shrink f ha hb e)
      rw [card_sdiff_of_subset (insert_subset ha (singleton_subset_iff.mpr hb)),
        card_insert_of_notMem (by simpa using ne),card_singleton]
      omega
    · have upper : S.card ≤ 10 := (card_le_univ S).trans (by simp)
      refine ⟨S,by omega,by rwa [show (S.card-4)/2=n+1 by omega],?_⟩
      intro a ha b hb
      by_contra! bad
      exact h ⟨a,ha,b,hb,fun v hv => by by_contra ne;exact bad v ne hv⟩

variable [CharP K 2] [Infinite K] [Algebra (ZMod 2) K]
    (u : Ix → K) (ind : AlgebraicIndependent (ZMod 2) u)
    (F : Subfield K) (hu : ∀ i, u i ∈ F)
    (s : Fin 10 → K) (hs : AlgebraicIndependent F s)
    (M : Fin 10 → Mask) (P : Fin 3 → Fin 3 → K) (L : Fin 3 → Out → K)
    (eq : ∀ a, obs u (M a) ∅ 0 3 (Eight.atY P (s a)) = Eight.atY L (s a))

def Table (u : Ix → K) (M : Fin 10 → Mask) (a : Fin 10) := ⇑(obs u (M a) ∅ 0 3)

lemma ker_diff {u : Ix → K} (inj : Function.Injective u) {A B : Mask} {v : Fin 3 → K}
    (eq : obs u A ∅ 0 3 v = obs u B ∅ 0 3 v) : Kernel u (diff A B) ∅ 0 v := by
  rw [← obs_zero inj (by simp),obs_diff,eq,CharTwo.add_self_eq_zero]

def Sparse (M : Mask) (O : Finset Ix) := ∃ U : Finset Ix, U.card ≤ 2 ∧ Gauge M U O

include ind hu hs eq in
theorem selection (ne : P ≠ 0) :
    ∃ S : Finset (Fin 10), (S.card = 6 ∨ S.card = 8 ∨ S.card = 10) ∧
    Forbid (Table u M) S ((S.card-4)/2) ∧
    ∀ a ∈ S, ∀ b ∈ S, Sparse (diff (M a) (M b)) ∅ ∨
      ∃ j, Gauge (diff (M a) (M b)) ∅ {j} := by
  have no : Forbid (Table u M) univ 3 :=
    Eight.no_stacks F s hs (fun a => obs u (M a) ∅ 0 3)
      (fun a => obs_mem F hu (M a)) P ne L univ (fun a _ => eq a)
  obtain ⟨S,size,f,g⟩ := choose_unmatched _ _ _ (by simp) no
  refine ⟨S,size,f,?_⟩
  intro a ha b hb
  obtain ⟨v,nv,e⟩ := g a ha b hb
  rcases local_quadratic u ind (fun _ : Unit => diff (M a) (M b)) ∅ (by simp) 0 v nv
    (fun _ => ker_diff ind.injective e) with ⟨U,b,h⟩|⟨j,_,h⟩
  · exact .inl ⟨U,b,h ()⟩
  · exact .inr ⟨j,h ()⟩

#print axioms selection
end
end Harborth.EvenStage.Nine
