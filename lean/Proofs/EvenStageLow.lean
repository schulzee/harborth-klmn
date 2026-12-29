import EvenStageStart

/-! Card 202, §4, equation (10). Only the first two stages can fail the
cyclic bound. The tier-zero and tier-one keys remove those exceptions. -/
namespace Harborth.EvenStage.OrderOne
open Harborth.Paper1 Harborth.Paper2
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d N : ℕ}

abbrev Tests (K : Type) := ℕ → ℕ → ℕ → ℕ → K
def E (F : Tests K) (r m k l : ℕ) := F (r+1) m k l + F r (m+1) k l

structure Low (a d N : ℕ) (F : ℕ → Tests K) : Prop where
  cyclic : ∀ i ≤ N, ∀ r m k l, r+3 ≤ d → k+2 ≤ a+i → E (F i) r m k l = 0
  keys : ∀ c ≤ 1, ∀ r m k l, r+c < d → m < d+c → k+c < a → l < a+c →
    E (F 0) r m (k+1) l + E (F 0) r m k (l+1) = 0
  shift : ∀ i < N, ∀ r m k l, E (F (i+1)) r m (k+1) l + E (F (i+1)) r m k (l+1) = E (F i) r m k l

omit [CharP K 2] in
theorem Low.zero {F : ℕ → Tests K} (h : Low a d N F) (ha : 2 ≤ a)
    (r m k l : ℕ) (hr : r+3 ≤ d) (hm : m < d) (hk : k ≤ a) (ht : k+l < 2*a) :
    E (F 0) r m k l = 0 := by
  have edge (v : ℕ) (hv : v ≤ a) : E (F 0) r m (a-1) v = 0 := by
    have e := h.keys 1 le_rfl r m (a-2) v (by omega) (by omega) (by omega) (by omega)
    rw [show a-2+1=a-1 by omega,h.cyclic 0 (by omega) r m (a-2) (v+1) hr (by omega),add_zero] at e
    exact e
  by_cases z : k+2 ≤ a
  · exact h.cyclic 0 (by omega) _ _ _ _ hr z
  by_cases eq : k=a
  · subst k
    have e := h.keys 0 (by omega) r m (a-1) l (by omega) (by omega) (by omega) (by omega)
    rw [show a-1+1=a by omega,edge _ (by omega),add_zero] at e
    exact e
  rw [show k=a-1 by omega]
  exact edge _ (by omega)

omit [CharP K 2] in
theorem Low.vanish {F : ℕ → Tests K} (h : Low a d N F) (ha : 2 ≤ a)
    (i r m k l : ℕ) (hi : i ≤ N) (hr : r+3 ≤ d) (hm : m < d) (hk : k ≤ a) (ht : k+l < 2*a) :
    E (F i) r m k l = 0 := by
  by_cases z : k+2 ≤ a+i
  · exact h.cyclic _ hi _ _ _ _ hr z
  by_cases e : i=0
  · subst i; exact h.zero ha r m k l hr hm hk ht
  have eq := h.shift 0 (by omega) r m (a-1) l
  rw [h.zero ha _ _ _ _ hr hm (by omega) (by omega),h.cyclic (0+1) (by omega) _ _ _ _ hr (by omega : a-1+2 ≤ a+(0+1)),add_zero,
      show a-1+1=k by omega,show 0+1=i by omega] at eq
  exact eq

def Identity (a d : ℕ) (F : Tests K) (Z : ℕ → ℕ → ℕ → K) :=
  ∀ p ≤ d, ∀ q < d, ∀ k ≤ a, ∀ l ≤ a, k+l < 2*a →
    Z p q (k+l) = F p q k l + F q p k l

theorem Low.response_zero {F : ℕ → Tests K} (h : Low a d N F) (ha : 2 ≤ a)
    {Z : ℕ → ℕ → ℕ → K} (i : ℕ) (hi : i ≤ N) (idn : Identity a d (F i) Z)
    (p q t : ℕ) (hp : p+2 ≤ d) (hq : q+2 ≤ d) (ht : t < 2*a) : Z p q t = 0 := by
  let k := min a t
  let l := t-a
  have split : k+l = t := by unfold k l; omega
  have hk : k ≤ a := min_le_left _ _
  have hl : l ≤ a := by unfold l; omega
  have eq : F i p q k l = F i q p k l := by
    apply shift_symmetry (H:=fun p q => F i p q k l) (d:=d-2) _ (by omega) (by omega)
    intro r hr m hm
    exact sub_eq_zero.mp (by rw [char2_sub_eq_add]; exact h.vanish ha i r m k l hi (by omega) (by omega) hk (by omega))
  rw [← split,idn p (by omega) q (by omega) k hk l hl (by omega),eq,char2_add_self]

#print axioms Low.response_zero
end
end Harborth.EvenStage.OrderOne

