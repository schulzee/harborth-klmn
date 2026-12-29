import EvenScalarCaps
import EvenScalarRecurrence
namespace Harborth.EvenScalar.Grid
noncomputable section
variable {K : Type} [Field K] {a d : ℕ}
variable (G : Grid K (2*a) (2*d)) (φ : Mask K (2*a) (2*d))
variable (ψ : Fin (2*d) → Fin (2*a) → Fin (2*d) → K)

/-- Only p ≤ d occurs in (C), and only p < d can matter to S₂. -/
def P₁ (J : Coeff K) (p : ℕ) : Tri K :=
  if p < d-1 then 0 else if p = d-1 then part a d J (d+1)
  else G.dv (part a d J d) (part a d J (d+1))

def P₂ (a d : ℕ) (J : Coeff K) (p : ℕ) : Tri K :=
  if p < d then 0 else part a d J (d+1)

def stages (J : ℕ → Coeff K) (Z : ℕ → ℕ → ℕ → ℕ → ℕ → K) : Sequence K where
  J := J
  F i := G.functional φ ψ (J i)
  P i j := if j = 0 then G.P₀ (J i) else if j = 1 then G.P₁ (J i) else P₂ a d (J i)
  Z := Z

/-- #202 stage inputs in the notation of #204 (A) through (C).
All moments F and leading projections P are fixed, not free parameters. -/
structure Premises (J : ℕ → Coeff K) (Z : ℕ → ℕ → ℕ → ℕ → ℕ → K) : Prop where
  support : Supported a d (J 0)
  keys : AllTiers a d (G.functional φ ψ (J 0))
  initial : ∀ i, (G.stages φ ψ J Z).Before G φ i → (G.stages φ ψ J Z).Half i →
    StageA a d (G.functional φ ψ (J i)) (Z i 0)
  diagonal : ∀ i, (G.stages φ ψ J Z).Before G φ i → (G.stages φ ψ J Z).Half i →
    Alternating a (J i) (d-2)
  first : ∀ i, (G.stages φ ψ J Z).Before G φ i → (G.stages φ ψ J Z).Half i →
    (G.stages φ ψ J Z).First G φ i → G.StageC φ (G.P₁ (J i)) (Z i 1)
  complete : ∀ i, (G.stages φ ψ J Z).Before G φ (i+1) →
    G.StageC φ (G.P₁ (J i)) (fun _ _ _ => 0) ∧
    G.StageC φ (P₂ a d (J i)) (fun _ _ _ => 0) ∧
    Z i 0 = (fun _ _ _ => 0) ∧ Divide (J i) (J (i+1))

variable {G φ ψ} {J : ℕ → Coeff K} {Z : ℕ → ℕ → ℕ → ℕ → ℕ → K}

theorem Premises.caps (T : G.Premises φ ψ J Z) (i : ℕ)
    (b : (G.stages φ ψ J Z).Before G φ i) : StageCaps a d i (J i) := by
  induction i with
  | zero => exact T.support.start
  | succ i ih => exact (T.complete i b).2.2.2.caps (ih (b.mono (by omega)))

theorem Premises.next (T : G.Premises φ ψ J Z) (hd : 3 ≤ d) (i : ℕ)
    (b : (G.stages φ ψ J Z).Before G φ (i+1)) :
    G.Complete φ (part a d (J (i+1)) (d+1)) (part a d (J (i+1)) d)
      (G.P₁ (J i)) (P₂ a d (J i)) := by
  obtain ⟨one,two,_,div⟩ := T.complete i b
  have eq := part_div (T.caps _ b) div
  refine ⟨one,two,fun m hm => by simp [P₁,hm],?_,?_,fun m hm => by simp [P₂,hm],?_⟩
  · simp [P₁,eq]
  · simp only [P₁,if_neg (show ¬ d < d-1 by omega),if_neg (show ¬ d = d-1 by omega),eq]
    funext x v y
    unfold dv w; ring
  simp [P₂,eq]

theorem Premises.laws (T : G.Premises φ ψ J Z) (ha : 3 ≤ a) (hd : 3 ≤ d) :
    (G.stages φ ψ J Z).Laws G φ := by
  refine ⟨G.start_data φ ψ ha hd T.support
      (T.initial 0 (fun _ l => by omega) (.inl rfl)) T.keys,T.caps,T.initial,T.diagonal,
    ?_,fun i _ => G.P₀_below (J i),fun i _ => G.P₀_low hd (J i),?_,T.next hd,
    fun i b => (T.complete i b).2.2.1,?_,?_,fun i b => (T.complete i b).2.2.2⟩
  · intro i b p _ q _ k hk l
    exact G.projection φ ψ (T.caps i b) p q k l hk
  · intro i b h x
    exact ⟨fun p hp => show G.P₁ (J i) p = 0 by simp [P₁,hp],T.first i b h x⟩
  · intro i b
    exact G.horizontal_div φ ψ hd (T.caps i (b.mono (by omega))) (T.caps _ b)
      (T.complete i b).2.2.2
  intro b f g e h
  have b₁ := b.mono (show 1 ≤ 2 by omega)
  have eq := G.functional_div φ ψ (T.caps 1 b₁) (T.complete 0 b₁).2.2.2
  simp only [Sequence.E,stages,add_add_add_comm
    (G.functional φ ψ (J 1) (f+1) g (e+1) h) (G.functional φ ψ (J 1) f (g+1) (e+1) h),eq]

def Premises.candidate (T : G.Premises φ ψ J Z) (ha : 3 ≤ a) (hd : 3 ≤ d) :
    G.Candidate φ (J 0) where
  R := G.stages φ ψ J Z
  start := rfl
  laws := T.laws ha hd
  keys := T.keys
  proj p _ q k hk l := G.projection φ ψ T.support.start p q k l (by omega)

theorem Candidate.detect [CharP K 2] [Infinite K] {L : Coeff K} (C : G.Candidate φ L)
    (ha : 3 ≤ a) (hd : 3 ≤ d) (ind : G.Independent) (bin : Binary φ) :
    G.X φ L = 0 ↔ L = 0 := by
  rw [← C.start]
  exact C.laws.detect ha hd ind bin

theorem Premises.detect [CharP K 2] [Infinite K] (T : G.Premises φ ψ J Z)
    (ha : 3 ≤ a) (hd : 3 ≤ d) (ind : G.Independent) (bin : Binary φ) :
    G.X φ (J 0) = 0 ↔ J 0 = 0 :=
  (T.candidate ha hd).detect ha hd ind bin

#print axioms Premises.detect
end
end Harborth.EvenScalar.Grid
