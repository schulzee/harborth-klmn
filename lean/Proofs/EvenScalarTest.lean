import EvenScalarDelta
namespace Harborth.EvenScalar.Grid
noncomputable section
variable {K : Type} [Field K] {a d : ℕ}
variable (G : Grid K (2*a) (2*d)) (φ : Mask K (2*a) (2*d))

def τ := ∑ j, G.u j

/-- #204 (X), explicit in the three upper u-coefficient polynomials.
The two deltas are functions of the terms of the input polynomial, not
independent parameters. -/
def X (J : Coeff K) := G.scalar φ G.τ (part a d J d) (part a d J (d+1))
  (Δ a d J (d-2)) (Δ a d J (d-1))

def Brackets (J : Coeff K) :=
  (∀ k < a-3, ∀ m ≤ d, ∀ l ≤ a, G.bracket φ (part a d J d) k m l = 0) ∧
  (∀ k < a-3, ∀ m ≤ d+1, ∀ l ≤ a+1, G.bracket φ (part a d J (d+1)) k m l = 0)

theorem X_zero : G.X φ 0 = 0 := by
  have z (f) : part a d (0 : Coeff K) f = 0 := by
    funext x v y
    simp [part,term]
  simp [X,scalar,H,z]

theorem X_no_strips (J : Coeff K) (h : part a d J d = 0) (i : part a d J (d+1) = 0) :
    G.X φ J = 0 := by simp [X,scalar,H,h,i]

variable [CharP K 2]

theorem X_sparse (ha : 3 ≤ a) (hd : 3 ≤ d) {F : Mask K (2*a) (2*d)}
    (split : Split φ F) (full : G.Full F) {J : Coeff K}
    (s : Supported a d J) (alt₀ : Alternating a J (d-2)) (alt₁ : Alternating a J (d-1))
    (br : G.Brackets φ J) : G.X φ J = 0 := by
  apply G.scalar_zero ha hd split full G.τ (part_D s) (part_U s)
  · intro t; subst a; exact part_three s
  · exact delta_low s ha hd
  · exact delta_high s ha hd
  · exact delta_diag alt₀
  · exact delta_diag alt₁
  · exact br.1
  · exact br.2

theorem X_count (ha : 3 ≤ a) (hd : 3 ≤ d)
    {F : Mask K (2*a) (2*d)} (split : Split φ F)
    (r : Finset (Fin (2*a))) (p : Fin (2*a) → Finset (Fin (2*a)))
    (c : Fin (2*a) → Fin (2*a) → Finset (Fin (2*d)))
    (nr : r.card ≤ a+1) (np : ∀ q, (p q).card ≤ a-3) (nc : ∀ i q, (c i q).card ≤ d+1)
    (cover : ∀ i q j, Changed F i q j → q ∈ r ∧ i ∈ p q ∧ j ∈ c i q)
    {J : Coeff K} (s : Supported a d J) (alt₀ : Alternating a J (d-2))
    (alt₁ : Alternating a J (d-1)) (br : G.Brackets φ J) : G.X φ J = 0 :=
  G.X_sparse φ ha hd split (rank_of_counts G.hs G.hu _ r p c nr np nc cover) s alt₀ alt₁ br

theorem X_additive (ha : 3 ≤ a) (hd : 3 ≤ d) (split : Split φ 0)
    {J : Coeff K} (s : Supported a d J) (alt₀ : Alternating a J (d-2))
    (alt₁ : Alternating a J (d-1)) : G.X φ J = 0 := by
  unfold X scalar
  have u := part_U s
  have dd := part_D s
  have dU : Box (2*a-2) (2*d-2) (2*a-3)
      (fun x v y => part a d J (d+1) x v y * Δ a d J (d-2) x v y) := by
    by_cases small : a = 3
    · subst a
      simp only [part_three s,Pi.zero_apply,zero_mul]
      exact ⟨fun _ _ => Deg.konst _,fun _ _ => Deg.konst _,fun _ _ => Deg.konst _⟩
    exact u.mul (delta_low s ha hd) (by omega) (by omega) (by omega)
  have dt := dd.add ((Box.konst G.τ).mul u (by omega) (by omega) (by omega))
  have prod := dU.add (dt.mul (delta_high s ha hd) (by omega) (by omega) (by omega))
  rw [G.visible split (Box.Y.mul prod (by omega) (by omega) (by omega))
    (fun x v => by simp [delta_diag alt₀,delta_diag alt₁])]
  simp [H]

omit [CharP K 2] in
/-- For a binary additive table, paths from column o are the single
edges (p,o). The resulting mask splits, with no transitivity premise. -/
theorem additive_mask (T : Fin (2*a) → Fin (2*a) → K)
    (V : Fin (2*d) → Fin (2*d) → K) (o : Fin (2*d)) :
    Split (fun p q j => 1 + T p q + V o j) 0 :=
  ⟨fun p q => 1 + T p q,fun _ j => V o j,fun _ _ => 0,fun _ _ _ _ => by simp⟩

#print axioms X_count
#print axioms X_additive
end
end Harborth.EvenScalar.Grid
