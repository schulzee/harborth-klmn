import TwoEven47GridPoint
import ThreeOdd47LiftDual
namespace Harborth.TwoEven47.Positive
open Even47 Finset Even47.Limits Even47.Ordered
open Harborth.EvenStage.OrderOne.Shift Harborth.TwoEven47.Special
open Harborth.ThreeOdd47.Slot.Lim (apart_eps tau_ne)
noncomputable section
variable {a d j : ℕ}
set_option maxHeartbeats 950000

open Matrix
variable {P : Coeff a d j} {f : Vec a d j} {D : B1 a d}
theorem reduce (hn : Normalized f P) (D : B1 a d)
    (e : Path.Powers) (ha : e.y < a) (hd : e.v ≤ d) :
    (∏ t : A d, emb a d (u t)) * rational D (numerator P) (mono e) =
    eps (K a d) ^ (2*a-1) * (eps (K a d))⁻¹ ^ e.y * raw D f e.s e.u (d+e.y-e.v) := by
  simp only [rational,Special.raw,numerator,Special.value,map_sum,mul_sum,sum_mul]
  apply sum_congr rfl;intro p _
  apply sum_congr rfl;intro q _
  simp_rw [sum_comm (s:=univ) (t:=(univ : Finset (Box a d j)))]
  apply sum_congr rfl;intro i _
  simpa only [mul_sum] using point D hn e ha hd p q i

theorem dual {m : ℕ} {Z : Type} [Field Z] {u : A a → Z} (hu : Function.Injective u)
    (h : m ≤ 2*a) (d : Fin m → Z) :
    ∃ c : A a → Z, ∀ i : Fin m, d i = ∑ p, u p ^ i.val * c p := by
  let D : Matrix (A a) (A a) Z := Matrix.of fun i p => u p ^ i.val
  have inj : Function.Injective D.mulVecLin := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hu
    intro i
    simp_rw [mul_comm (f _)]
    exact congrFun hf i
  let e : A a → Z := fun i => if hi : i.val < m then d ⟨i.val,hi⟩ else 0
  obtain ⟨c,hc⟩ := LinearMap.surjective_of_injective inj e
  refine ⟨c,fun i => ?_⟩
  have he : d i = e ⟨i.val,by omega⟩ := by simp [e]
  rw [he,← hc]
  rfl


theorem mulA (hf : f ∈ specA D j) (hj : j ≤ a) :
    ∃ c : A d → A a → Ext a d, ∀ (e : Fin (a+j)) (g : Fin (d+j)) (h : Fin (a+d)),
      raw D f e.val g.val h.val =
      ∑ q : A d, emb a d (u q) ^ g.val * (emb a d (u q))⁻¹ ^ h.val *
        ∑ p : A a, emb a d (s p) ^ e.val * c q p := by
  obtain ⟨w,hw⟩ := raw_rhs hf
  choose c hc using fun q : A d => dual ((emb a d).injective.comp s_injective)
    (m:=a+j) (by omega) (fun i => w (i,q))
  refine ⟨c,?_⟩
  intro e g h
  rw [hw]
  apply sum_congr rfl; intro q _
  rw [hc q e];rfl

#print axioms reduce
#print axioms mulA
end
end Harborth.TwoEven47.Positive
