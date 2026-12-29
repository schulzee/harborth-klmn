import SplitAllKey
/-! Card 129, Theorem 1. Both moves before translation. -/
namespace Harborth.EvenStage.Cluster
open Harborth.Paper1 Harborth.SplitAll OrderOne.Shift BundleAll Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {m n N M a d L : ℕ}
  {J : Array4 K m n} {h : I m} {w : I n}

def Pass (D : Data K N M) (r : Fin N) (A p b α : ℕ) : Prop :=
  ∀ {m n : ℕ} {J : Array4 K m n} {h : I m}, h.val = α → Peak J h →
    FaceCap J h A p b → Crossing D J →
    Tests D.u D.x A b p (fun z i j => D.matrix r i z j) (face J h) → False

theorem split_pass [Infinite K] {A p b α : ℕ} (D : Data K N M) (r : Fin N)
    {B : Fin N → Bool} {C : Fin M → Bool}
    (split : ∀ u z i j, D.matrix u i z j = entry K B C u z i j)
    (size : A+b+3=M) (quota : 2*(p+1) ≤ N) (cap : α+p+2 ≤ N) :
    Pass D r A p b α := by
  intro m n J h eq top bd cross tests
  simp_rw [split] at tests
  exact face_ne top (strip D.hu D.hx size quota (by omega : h.val+p+2 ≤ N)
    (box bd) (represent bd) B C r (lines top cross split) tests)

variable {D : Data K (2*a+1) (2*d)} {r : Fin (2*a+1)} {t : Fin (2*d)}

lemma key_zero (cond : Conditions D r t L (value J)) (c k l f g : ℕ)
    (hc : c ≤ L) (hf : f+c < d) (hg : g < d+c) (hk : k+c ≤ a) (hl : l ≤ a+c) :
    key D r t (switch J) k l f g = 0 := by
  have z := cond.2 c hc f g k l hf hg hk hl
  rw [Eight.Odd.keySum_quad] at z
  simp only [key,swap_val]
  exact z

set_option maxHeartbeats 1800000
theorem prepare_row (cond : Conditions D r t L (value J))
    (cap : SumCaps a d L (switch J)) (col : Peak J h) (row : Peak (switch J) w)
    (u : ℕ) (eq : w.val+1 = a+u) (hu : 2 ≤ u) (hd : u+2 ≤ d) (ha : u < a)
    (hl : u ≤ L) (admit : h.val+1 ≤ d+u)
    (pass : Pass D r (d+u-1) (a-u-1) (d-u-2) (a-1+u)) : False := by
  refine pass (by omega : w.val = a-1+u) row ?_ (Conditions.cross D r t cond) ?_
  · intro j k l nz
    have z := cap w j k l nz
    unfold caps at z
    have := col.top k l w j nz
    omega
  intro f g l hf hg hit
  rw [← key_top D r t row (w:=h) col (a-u) l f g (by omega) (by omega)]
  exact key_zero cond u _ _ _ _ hl (by omega) (by omega) (by omega) (by omega)

theorem prepare_col (cond : Conditions D r t L (value J))
    (cap : SumCaps a d L (switch J)) (col : Peak J h) (row : Peak (switch J) w)
    (u : ℕ) (eq : h.val+1 = d+u) (hu : 1 ≤ u) (hd : u < d) (ha : u+2 ≤ a)
    (hl : u ≤ L) (admit : w.val ≤ a+u)
    (pass : Pass D.transpose t (a+u) (d-u-1) (a-u-2) (d-1+u)) : False := by
  refine pass (by omega : h.val = d-1+u) col ?_ (Conditions.cross D r t cond).swap ?_
  · intro j k l nz
    have z := cap k l h j nz
    unfold caps at z
    have := row.top k l h j nz
    omega
  intro f g l hf hg hit
  rw [← key_top D.transpose t r col row (d-1-u) l f g (by omega) (by omega)]
  rw [show J = switch (switch J) from rfl, key_swap]
  exact key_zero cond u _ _ _ _ hl (by omega) (by omega) (by omega) (by omega)

def RowSteps (D : Data K (2*a+1) (2*d)) (r : Fin (2*a+1)) (L : ℕ) :=
  ∀ u, 2 ≤ u → u ≤ L → u+2 ≤ d → Pass D r (d+u-1) (a-u-1) (d-u-2) (a-1+u)

def ColSteps (D : Data K (2*a+1) (2*d)) (t : Fin (2*d)) (L : ℕ) :=
  ∀ u, 1 ≤ u → u ≤ L → u+2 ≤ a →
    Pass D.transpose t (a+u) (d-u-1) (a-u-2) (d-1+u)

theorem preparatory (la : L < a) (ld : L < d) (cond : Conditions D r t L (value J))
    (cap : SumCaps a d L (switch J)) (rows : RowSteps D r L) (cols : ColSteps D t L) :
    ∀ i j k l, J i j k l ≠ 0 → k.val ≤ a := by
  intro i j k l nz
  by_contra bad
  have ne : J ≠ 0 := by intro e; exact nz (by rw [e];rfl)
  obtain ⟨h,col⟩ := peak ne
  obtain ⟨w,row⟩ := peak (switch_ne ne)
  have high := row.top k l i j nz
  obtain ⟨j',k',l',e⟩ := col.nz
  obtain ⟨j'',k'',l'',e'⟩ := row.nz
  have cz := cap k' l' h j' e
  have rz := cap w j'' k'' l'' e'
  unfold caps at cz rz
  by_cases hle : h.val+a ≤ w.val+d
  · exact prepare_row cond cap col row (w.val+1-a) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (rows _ (by omega) (by omega) (by omega))
  exact prepare_col cond cap col row (h.val+1-d) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (cols _ (by omega) (by omega) (by omega))

#print axioms preparatory
#print axioms split_pass
end
end Harborth.EvenStage.Cluster
