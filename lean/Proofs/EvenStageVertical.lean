import EvenStageInitialTests
/-! Card 202, Lemma 9. Iterate the row projection recurrence instead
of introducing a formal Laurent series. The two reductions below
account for every occurrence, including repeated binomial terms. -/
namespace Harborth.EvenStage.General
open Harborth.EvenScalar Harborth.EvenScalar.Grid Harborth.Paper1
noncomputable section
variable {K : Type} [Field K] {a d i L : ℕ}
variable (V : Grid K (2*d) (2*a)) (ψ : EvenScalar.Mask K (2*d) (2*a))

def raised (W : Func K) (i : ℕ) : Func K := fun u s v y => (s+y)^i * W u s v y

def projection (W : Func K) (k : ℕ) : EvenScalar.Tri K := fun u y v =>
  ∑ b, lagrangeWeight V.u b * V.u b ^ k * W u (V.u b) v y

def vertical (W : Func K) (r m k l : ℕ) := V.bracket ψ (projection V W k) r l m

lemma recurrence (W : Func K) (r m k l : ℕ) :
    vertical V ψ (raised W (i+1)) r m k l =
      vertical V ψ (raised W i) r m (k+1) l + vertical V ψ (raised W i) r m k (l+1) := by
  simp only [vertical,bracket,H,projection,raised,Finset.mul_sum,Finset.sum_mul,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => by ring

lemma power_zero (W : Func K) (i : ℕ)
    (cap : ∀ u v y, Deg (2*a-2) (fun s => raised W i u s v y)) (r m l : ℕ) :
    vertical V ψ (raised W i) r m 0 l = 0 := by
  have z : projection V (raised W i) 0 = 0 := by
    funext u y v
    simpa only [projection,pow_zero,mul_one,Pi.zero_apply] using (cap u v y).sum V.hu V.col
  simp [vertical,z,bracket,H]

lemma vertical_iterate (W : Func K) (r m k l : ℕ)
    (cap : ∀ n ≤ i, ∀ u v y, Deg (2*a-2) (fun s => raised W n u s v y))
    (terms : ∀ j q, i+1+j+q = k → vertical V ψ (raised W (i+1)) r m q (l+j) = 0) :
    vertical V ψ W r m k l = 0 := by
  suffices ∀ n ≤ i+1, ∀ b z,
      (∀ j q, i+1+j+q = n+b → vertical V ψ (raised W (i+1)) r m q (z+j) = 0) →
      vertical V ψ (raised W n) r m b z = 0 by
    have eq : raised W 0 = W := by funext u s v y; simp [raised]
    simpa only [eq] using this 0 (by omega) k l (fun j q h => terms j q (by omega))
  intro n hn b
  induction b generalizing n with
  | zero =>
    intro z known
    by_cases h : n = i+1
    · subst n; exact known 0 0 (by omega)
    exact power_zero V ψ W n (cap _ (by omega)) r m z
  | succ b ih =>
    intro z known
    by_cases h : n = i+1
    · subst n; exact known 0 _ (by omega)
    have left := ih (n+1) (by omega) z (fun j q t => known j q (by omega))
    have right := ih n hn (z+1) (fun j q t => by
      rw [show z+1+j=z+(j+1) by omega]
      exact known _ q (by omega))
    rwa [recurrence,right,add_zero] at left

def VerticalInfo (J : Expansion4 K a d L) :=
  ∀ t, 1 ≤ t → t ≤ depth L d →
    InitialBox V ψ t L (J.Q V (a-1-t)) ∧ FullBox V ψ t (J.Q V (a-1-t))

theorem vertical_zero {J : Expansion4 K a d L} (info : VerticalInfo V ψ J)
    (W : Func K) (eq : raised W i = J.eval)
    (cap : ∀ n ≤ i, ∀ u v y, Deg (2*a-2) (fun s => raised W n u s v y))
    {r m k l : ℕ} (hk : k < a+i) (rm : r+m+2 ≤ 2*d) (km : k+m < a+d+i)
    (kr : k+r+1 ≤ a+d+i) (kl : k+l+(r+1-d) < 2*a+i) :
    vertical V ψ W r m k l = 0 := by
  apply vertical_iterate V ψ W _ _ _ _ cap
  intro j q hq
  have id : projection V (raised W (i+1)) q = J.Q V q := by
    funext u y v
    rw [J.project,projection,← eq]
    exact Finset.sum_congr rfl fun b _ => by unfold raised; ring
  rw [vertical,id]
  let t := a-1-q
  by_cases high : t ≤ depth L d
  · have ht : 1 ≤ t := by unfold t; omega
    have qt : q = a-1-t := by unfold t; omega
    rw [qt]
    obtain ⟨base,boxes⟩ := info t ht high
    have st : k+t = a+i+j := by unfold t; omega
    by_cases hm : m < d+t-1
    · exact boxes (r+1-d) (by omega) _ (by omega) _ (by omega) _ (by omega)
    exact base _ _ _ (by omega) (by omega) (by omega) rm (by omega)
  have h : q < a-1-depth L d := by unfold t at high; omega
  simp [J.low V _ h,bracket,H]

#print axioms vertical_zero
end
end Harborth.EvenStage.General

