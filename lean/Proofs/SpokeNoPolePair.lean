import SpokeNoPoleStar
import PencilTransport
namespace Harborth.BasePaper.Spoke.NoPole
open Harborth.ParallelSmallOdd Harborth.Paper1 Harborth.Upper Harborth.BasePaper.Pencil Finset
noncomputable section
variable {K : Type} [Field K] {l m n b : ℕ} (s : Fin l → K) (P : TripArc.Stars l m n)

def test (b : ℕ) (i j : Fin m) : Box K (b+1) →ₗ[K] Box K b :=
  pair (col s n i) (col s n j) P b

lemma test_apply (i j : Fin m) (f : Box K (b+1)) (a c : Fin (b+1)) :
    test s P b i j f a c = ∑ u, ∑ v, (den s u)⁻¹ * (den s v)⁻¹ *
      ev _ (s u) (s v) f * s u ^ a.val * s v ^ c.val * P.matrix K (.inl (u,i)) (.inl (v,j)) := by
  rw [test,pair_apply]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  dsimp [col]
  have e : vec _ (fun r => s u ^ r) (fun r => s v ^ r) f = ev _ (s u) (s v) f := rfl
  rw [e]
  ring

lemma test_mono (i j : Fin m) (r t : Fin (b+2)) (a c : Fin (b+1)) :
    test s P b i j (monoBiv r t) a c = ∑ u, (den s u)⁻¹ * s u ^ (a.val+r.val) *
      ∑ v, (den s v)⁻¹ * s v ^ (c.val+t.val) * P.matrix K (.inl (u,i)) (.inl (v,j)) := by
  rw [test_apply]
  refine sum_congr rfl fun u _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by rw [ev_apply,evalBiv_monoBiv,pow_add,pow_add]; ring

variable [CharP K 2]
theorem balance_mono (hs : Function.Injective s) (size : l = 2*b+3)
    (i j k : Fin m) (r t : Fin (b+2)) (a c : Fin (b+1)) :
    test s P b i j (monoBiv r t) a c + test s P b i k (monoBiv r t) a c +
      (test s P b k j (monoBiv r t) a c + test s P b k k (monoBiv r t) a c) = 0 := by
  have e := P.matrix_product (column_cycle s hs i k (a.val+r.val) (by omega))
    (column_cycle s hs j k (c.val+t.val) (by omega))
  simp_rw [mul_assoc,← mul_sum] at e
  rw [column_sum] at e
  simp_rw [column_sum,mul_add,sum_add_distrib] at e
  simpa only [test_mono] using e

theorem balance (hs : Function.Injective s) (size : l = 2*b+3)
    (i j k : Fin m) (f : Box K (b+1)) :
    test s P b i j f + test s P b i k f +
    (test s P b k j f + test s P b k k f) = 0 := by
  rw [Grid.mono_expand f]
  simp only [map_sum,map_smul,← sum_add_distrib,← smul_add]
  refine sum_eq_zero fun r _ => sum_eq_zero fun t _ => ?_
  rw [show test s P b i j (monoBiv r t) + test s P b i k (monoBiv r t) +
      (test s P b k j (monoBiv r t) + test s P b k k (monoBiv r t)) = 0
    by funext a c; exact balance_mono s P hs size i j k r t a c,smul_zero]

#print axioms balance
end
end Harborth.BasePaper.Spoke.NoPole
