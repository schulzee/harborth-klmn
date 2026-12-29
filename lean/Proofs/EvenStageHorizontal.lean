import EvenStageVerticalBox
import EvenStageFace
/-! Card 202, condition (12) and Lemma 7. Strips use the absolute
column exponent f=d−1+c so the negative tiers need no casts. -/
namespace Harborth.EvenStage.General
open Harborth.EvenScalar Harborth.EvenScalar.Grid
noncomputable section
variable {K : Type} [Field K] {a d t L : ℕ}
variable (G : Grid K (2*a) (2*d)) (φ : Mask K (2*a) (2*d))

def depth (L d : ℕ) := min L (d-2)

def Separates (L : ℕ) :=
  ∀ f, d-2-depth L d ≤ f → f < d+L →
  ∀ h : Fin (2*a) → Fin (2*d) → K, (∀ p j, (∀ q, φ p q j = 0) → h p j = 0) →
  (∀ k < a-1-depth L d, ∀ m ≤ f, (∑ p, (∑ j, h p j * G.u j ^ m) * G.s p ^ k) = 0) →
    ∀ p, ∀ m ≤ f, (∑ j, h p j * G.u j ^ m) = 0

theorem separates_sources (I : Finset (Fin (2*a))) (thin : I.card ≤ a-1-depth L d)
    (outside : ∀ p ∉ I, ∀ q j, φ p q j = 0) : Separates G φ L := by
  intro f _ _ h supp low p m hm
  have z : (fun p => ∑ j, h p j * G.u j ^ m) = 0 := by
    apply powers_vanish I thin G.hs
    · intro i hi
      simp [fun j => supp i j (fun q => outside i hi q j)]
    exact fun k hk => low k hk m hm
  exact congrFun z p

theorem separates_local (I : Finset (Fin (2*d))) (small : I.card ≤ d-1-depth L d)
    (J : Fin (2*d) → Finset (Fin (2*a))) (thin : ∀ j, (J j).card ≤ a-1-depth L d)
    (outside : ∀ p q j, j ∉ I ∨ p ∉ J j → φ p q j = 0) : Separates G φ L := by
  intro f hf _ h supp low p m hm
  have hd := G.col
  have ht : depth L d ≤ d-2 := min_le_right _ _
  have one (k) (hk : k < a-1-depth L d) : (fun j => ∑ p, h p j * G.s p ^ k) = 0 := by
    apply powers_vanish I small G.hu
    · intro j hj
      simp [fun i => supp i j (fun q => outside i q j (.inl hj))]
    intro n hn
    rw [← low k hk n (by omega)]
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  apply Finset.sum_eq_zero
  intro j _
  have e : (fun p => h p j) = 0 := by
    apply powers_vanish (J j) (thin j) G.hs
    · exact fun i hi => supp i j (fun q => outside i q j (.inr hi))
    exact fun k hk => congrFun (one k hk) j
  rw [show h p j = 0 from congrFun e p,zero_mul]

def U (f : ℕ) (D : EvenScalar.Tri K) :=
  ∀ k, ∀ m ≤ f, ∀ l, l+d ≤ a+f → G.bracket φ D k m l = 0

theorem U_extend (sep : Separates G φ L) (f : ℕ) (hf : d-2-depth L d ≤ f) (hi : f < d+L)
    (D : EvenScalar.Tri K)
    (z : ∀ k < a-1-depth L d, ∀ m ≤ f, ∀ l, l+d ≤ a+f → G.bracket φ D k m l = 0) :
    U G φ f D := by
  intro k m hm l hl
  let h := fun p j => ∑ q, G.cell φ D p q j * G.s q ^ l
  have rep (k m) : G.bracket φ D k m l = ∑ p, (∑ j, h p j * G.u j ^ m) * G.s p ^ k := by
    rw [G.bracket_eq]
    simp only [h,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun q _ => by ring
  have ez := sep f hf hi h (fun p j t => by simp [h,cell,t])
    (fun i it n nt => (rep i n).symm.trans (z i it n nt l hl))
  rw [rep]
  exact Finset.sum_eq_zero fun p _ => by rw [ez p m hm,zero_mul]

def horizontal (L : ℕ) (D : ℕ → EvenScalar.Tri K) (r m k l : ℕ) :=
  ∑ f : Fin (d+L), (G.μ (r+f.val+1) * G.bracket φ (D f) k m l +
    G.μ (r+f.val) * G.bracket φ (D f) k (m+1) l)

def AllU (L : ℕ) (D : ℕ → EvenScalar.Tri K) :=
  ∀ f, d-2-depth L d ≤ f → f < d+L → U G φ f (D f)

theorem initial_strips (hL : L < d) (sep : Separates G φ L) (D : ℕ → EvenScalar.Tri K)
    (keys : ∀ f, d-2-depth L d ≤ f → f < d+L →
      ∀ k < a-1-depth L d, ∀ m ≤ f, ∀ l, l+d ≤ a+f →
        horizontal G φ L D (2*d-2-f) m k l = 0) :
    AllU G φ L D := by
  intro f hf hi
  generalize e : d+L-f = n
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    apply U_extend G φ sep _ hf hi
    intro k hk m hm l hl
    have z := keys _ hf hi k hk m hm l hl
    unfold horizontal at z
    rw [Finset.sum_eq_single_of_mem (⟨f,hi⟩ : Fin (d+L)) (Finset.mem_univ _)] at z
    · simp only at z
      rwa [G.mu_top (by omega),G.mu_zero (by omega),zero_mul,add_zero,one_mul] at z
    intro i _ ne
    simp only [Ne, Fin.ext_iff] at ne
    by_cases h : i.val < f
    · rw [G.mu_zero (by omega),G.mu_zero (by omega),zero_mul,zero_mul,zero_add]
    have t := ih (d+L-i.val) (by omega) i.val (by omega) i.isLt rfl
    rw [t k m (by omega) l (by omega),t k (m+1) (by omega) l (by omega),mul_zero,mul_zero,zero_add]
#print axioms initial_strips
end
end Harborth.EvenStage.General

