import CubicValSpan
import CubicDetectorThree
namespace Harborth.BasePaper.Spoke.Cubic.Val
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage
noncomputable section
variable {k L : Type} [Field k] [Field L] [Algebra k L]
set_option maxHeartbeats 1300000

def probe (u : Fin 8 → L) (T : Tournament (Fin 8)) (f : Tri L 8) (p q n : ℕ) :=
  response T u (fun x y => (x-y)^n * Tri.value f x y) p q

def project (π : L →ₗ[k] k) (w : L) (f : Tri L 8) : Tri k 8 := fun i j => π (w * f i j)

lemma map_probe (u : Fin 8 → k) (T : Tournament (Fin 8)) (f : Tri L 8)
    (p q n : ℕ) (w : L) (π : L →ₗ[k] k) :
    π (w * probe (algebraMap k L ∘ u) T f p q n) = probe u T (project π w f) p q n := by
  simp only [probe,response,Tri.value,Finset.mul_sum,Finset.sum_mul,map_sum,project]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun t _ => ?_
  let z := tourEntry (K:=k) (T.adj i j) * lagWt u i * lagWt u j *
    (u i-u j) * (u i-u j)^n * u i^b.val * u j^t.val * (u i^p * u j^q)
  have e := π.map_smul z (w*f b t)
  rw [Algebra.smul_def,smul_eq_mul] at e
  refine Eq.trans ?_ (e.trans ?_)
  · congr 1
    simp only [z,lagWt_eq_lagrangeWeight,lagrangeWeight,map_inv₀,map_prod,map_sub,map_mul,
      map_pow,tourEntry,apply_ite (algebraMap k L),map_one,map_zero,Function.comp_apply]
    ring
  unfold z; ring

lemma probe_moment (u : Fin 8 → L) (T : Tournament (Fin 8)) (f : Fin 11 → Tri L 8)
    (p q n : ℕ) (w : Fin 11 → L) (mom : ∀ i j, (∑ a, w a * f a i j) = 0) :
    (∑ a, w a * probe u T (f a) p q n) = 0 := by
  have e : (∑ a, w a * probe u T (f a) p q n) =
      probe u T (fun i j => ∑ a, w a * f a i j) p q n := by
    simp only [probe,response,Tri.value,Finset.mul_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun a _ => by ring
  rw [e]
  simp [probe,response,Tri.value,mom]

theorem map_test (u : Fin 8 → k) (T : Tournament (Fin 8)) (f : Tri L 8)
    (p q : ℕ) (w : L) (π : L →ₗ[k] k) :
    π (w * test (algebraMap k L ∘ u) T f p q) = test u T (project π w f) p q := by
  simpa only [probe,pow_one,test] using map_probe u T f p q 1 w π

#print axioms map_test
end
end Harborth.BasePaper.Spoke.Cubic.Val

