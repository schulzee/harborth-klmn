import EvenScalarBoxes
namespace Harborth.EvenScalar.Grid
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d i : ℕ}
variable (G : Grid K (2*a) (2*d)) (φ : Mask K (2*a) (2*d))

def w (P : Tri K) : Tri K := fun x v y => (x+y) * P x v y
def dv (G : Grid K (2*a) (2*d)) (D U : Tri K) : Tri K :=
  fun x v y => D x v y + (v + G.τ) * U x v y

omit [CharP K 2] in
theorem expand_dv (D U : Tri K) (m k l : ℕ) :
    G.mom φ (w (G.dv D U)) m k l =
      G.bracket φ D k m l + G.bracket φ U k (m+1) l + G.τ * G.bracket φ U k m l := by
  simp only [mom,bracket,H,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ =>
    Finset.sum_congr rfl fun j _ => ?_
  unfold w dv; ring

/-- The two identities (C) when K_b = 0, and the three leading
coefficients of P₁ and P₂ after division by w. -/
structure Complete (U D : Tri K) (P₁ P₂ : ℕ → Tri K) : Prop where
  one : G.StageC φ P₁ (fun _ _ _ => 0)
  two : G.StageC φ P₂ (fun _ _ _ => 0)
  one_low : ∀ m < d-1, P₁ m = 0
  one_next : P₁ (d-1) = w U
  one_top : P₁ d = w (G.dv D U)
  two_low : ∀ m < d, P₂ m = 0
  two_top : P₂ d = w U

variable {G φ} {P₁ P₂ : ℕ → Tri K}

theorem Complete.boxes (ha : 3 ≤ a) (ind : G.Independent) (bin : Binary φ)
    {J : Coeff K} (s : StageCaps a d (i+1) J)
    (c : G.Complete φ (part a d J (d+1)) (part a d J d) P₁ P₂) :
    G.Boxes φ (part a d J (d+1)) (part a d J d) := by
  have base : G.Initial φ (part a d J (d+1)) := by
    intro k hk m hm l hl
    have h := c.two d le_rfl m hm k hk l hl
    rw [c.two_top,c.two_low _ hm,show G.mom φ 0 d k l = 0 by simp [mom,H],add_zero] at h
    exact h.symm
  have u := G.lift_U φ ind bin ha s base
  refine ⟨u,G.lift_D φ ind bin s ?_⟩
  intro k hk m hm l hl
  have h := c.one d le_rfl m hm k hk l hl
  have z : G.mom φ (P₁ m) d k l = 0 := by
    by_cases lo : m < d-1
    · simp [c.one_low _ lo,mom,H]
    rw [show m = d-1 by omega,c.one_next]
    exact u k hk.le d (by omega) l (by omega)
  rw [z,add_zero,c.one_top,expand_dv,u k hk.le (m+1) (by omega) l (by omega),
    u k hk.le m (by omega) l (by omega),mul_zero,add_zero,add_zero] at h
  exact h.symm

/-- The horizontal projections of the two upper tiers, at zero. -/
theorem brackets_of_tiers {J F : Coeff K} (G : Grid K (2*a) (2*d))
    (φ : Mask K (2*a) (2*d)) (hd : 3 ≤ d)
    (project : ∀ r m k l, (r = d-3 ∨ r = d-2) → k < a-3 →
      (F (r+1) m (k+1) l + F r (m+1) (k+1) l +
      (F (r+1) m k (l+1) + F r (m+1) k (l+1))) =
      if r = d-3 then G.bracket φ (part a d J (d+1)) k m l
      else G.mom φ (w (G.dv (part a d J d) (part a d J (d+1)))) m k l)
    (high : ∀ m ≤ d+1, ∀ k < a-3, ∀ l ≤ a+1,
      F (d-3+1) m (k+1) l + F (d-3) (m+1) (k+1) l =
        F (d-3+1) m k (l+1) + F (d-3) (m+1) k (l+1))
    (mid : ∀ m ≤ d, ∀ k < a-3, ∀ l ≤ a,
      F (d-2+1) m (k+1) l + F (d-2) (m+1) (k+1) l =
        F (d-2+1) m k (l+1) + F (d-2) (m+1) k (l+1)) :
    G.Brackets φ J := by
  have u : ∀ k < a-3, ∀ m ≤ d+1, ∀ l ≤ a+1, G.bracket φ (part a d J (d+1)) k m l = 0 := by
    intro k hk m hm l hl
    have h := project (d-3) m k l (by omega) hk
    rw [high m hm k hk l hl,CharTwo.add_self_eq_zero,if_pos rfl] at h
    exact h.symm
  refine ⟨?_,u⟩
  intro k hk m hm l hl
  have h := project (d-2) m k l (by omega) hk
  rw [mid m hm k hk l hl,CharTwo.add_self_eq_zero,if_neg (by omega),expand_dv,
    u k hk (m+1) (by omega) l (by omega),u k hk m (by omega) l (by omega),
    mul_zero,add_zero,add_zero] at h
  exact h.symm

#print axioms Complete.boxes
#print axioms brackets_of_tiers
end
end Harborth.EvenScalar.Grid
