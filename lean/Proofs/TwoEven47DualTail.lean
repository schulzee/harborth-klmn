import TwoEven47DualBase
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 (B1 K A s u)
open Harborth.TwoEven47.Exchange (scalar)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ}
set_option maxHeartbeats 1000000

variable {G : B1 a b} {T : Tail a b} {J : Poly a b}

theorem swap_test {P Q : Pred} {f : Poly a b}
    (h : ∀ E ∈ span a b P, M G (wz * f * E) = 0)
    (hp : ∀ i j s t, Q i j s t → P j i t s) :
    ∀ E ∈ span b a Q, M (dual G) (wz * swap f * E) = 0 := by
  intro E he
  apply span_test he
  intro i j s t q
  have e := congrArg scalar (h (mono j i t s) (mono_mem (hp _ _ _ _ q)))
  rw [← M_swap,map_mul swap,map_mul swap,swap_wz,swap_mono,map_zero] at e
  exact e

def swapT (T : Tail a b) : Tail b a where
  e i := swap (T.e i)
  r i := swap (T.r i)
  recurs i := by
    have pv : swap (v : Poly a b) = v := by
      rw [v,map_mul swap,swap_X,swap_X,mul_comm];rfl
    rw [T.recurs i,map_add,map_mul swap,pv]
  finite := by
    obtain ⟨n,h⟩ := T.finite
    exact ⟨n,fun i hi => by rw [h i hi,map_zero]⟩


theorem swap_dvd (h : eta ∣ swap J) : xi ∣ J := by
  rw [← swap_xi] at h
  simpa only [RingEquiv.symm_apply_apply] using map_dvd swap.symm h

theorem exchange (H : PositiveX (dual G) (swapT T)) : PositiveY G T := by
  intro i x y s t h
  apply scalar.injective
  rw [← M_swap,map_zero,map_mul swap,map_mul swap,swap_eta,swap_mono]
  exact H i y x t s h

theorem Regular.swap (h : Regular G T) : Regular (dual G) (swapT T) :=
  ⟨fun i => span_swap (h.size i) (by unfold dim; intros; omega),
    fun i => swap_test (h.van i) (by unfold tbox; intros; omega)⟩

theorem Strong.swap (h : Strong G T) : Strong (dual G) (swapT T) :=
  ⟨fun i => span_swap (h.size i) (by unfold dim; intros; omega),
    fun i => swap_test (h.van i) (by unfold ordinary; intros; omega)⟩

theorem swap_center (T : Tail a b) (J : Poly a b) :
    swap (center T J) = center (swapT T) (swap J) := by
  rw [center,map_add,map_add,swap_rev]
  rfl

#print axioms exchange
#print axioms swap_dvd
#print axioms Regular.swap
#print axioms Strong.swap
end
end Harborth.TwoEven47.Inject
