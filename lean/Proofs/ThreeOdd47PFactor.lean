import ThreeOdd47PDivision
import TwoEven47QMoment

namespace Harborth.ThreeOdd47.PDiv
open Finset Module Polynomial
open Harborth.Even47 (A BoxIndex BipTable F weight)
open Harborth.EvenStage.Positive.Filtration
open Harborth.TwoEven47.TraceSystem
noncomputable section
variable {k n t : ℕ} {Z : Type} [Field Z] [Algebra F Z] [CharP Z 2]
variable (B : BipTable k (Fin n)) (l : A k → Z) (y : Fin n → Z) (b : Fin n)
abbrev Source (B : BipTable k (Fin n)) (l : A k → Z) (y : Fin n → Z) (b : Fin n) (t : ℕ) :=
  ↥(Pspace B l y b l t)
variable (f : Source B l y b t)

def leftCoeff (e : Fin t) : Source B l y b t →ₗ[Z] (Rect k → Z) where
  toFun v i := (v.val (.inl (i.2,e))).coeff i.1.val
  map_add' := by intros; ext; simp
  map_smul' := by intros; ext; simp

omit [CharP Z 2] in
theorem entry (e : Fin t) (r : A k) (s : Z) :
    (∑ i : Rect k, leftCoeff B l y b e f i * l r ^ i.1.val * s ^ i.2.val) =
      ∑ j : Fin k, s ^ j.val * (f.val (.inl (j,e))).eval (l r) := by
  have h (j : Fin k) : (f.val (.inl (j,e))).degree < ↑(k+1) :=
    lt_of_lt_of_le (mem_box.mp (mem_space.mp f.property).1 _) (by norm_cast;omega)
  rw [Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro j _
  dsimp only
  rw [← sum_mul,mul_comm (s^j.val)]
  exact congrArg (· * s ^ j.val)
    (eval_eq_sum_degreeLTEquiv (mem_degreeLT.mpr (h j)) (l r)).symm

omit [CharP Z 2] in
theorem zero_trace (hl : Function.Injective l) (e : Fin t) :
    trace Z k (leftCoeff B l y b e f) = 0 := by
  apply TwoEven47.recover hl (m:=2*k) (by simp [A])
  intro r
  have z := ((mem_P B l y b r _).mp ((mem_space.mp f.property).2 r)).1 e
  simp only [ev_apply] at z
  rw [← entry B l y b f e r (l r)] at z
  refine Eq.trans ?_ z
  simp only [trace,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [Pi.single_apply,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true,collapse,pow_add,mul_assoc]

variable (hk : 2 ≤ k)
def unpack (Z : Type) [Field Z] (hk : 2 ≤ k) :=
  Classical.choose ((raise Z hk).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (inject hk)))

omit [CharP Z 2] [Algebra F Z] in
theorem unpack_raise (w : BoxIndex k → Z) : unpack Z hk (raise Z hk w) = w :=
  LinearMap.congr_fun (Classical.choose_spec ((raise Z hk).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (inject hk)))) w

def quot (t : ℕ) (hk : 2 ≤ k) : Source B l y b t →ₗ[Z] (Fin t × BoxIndex k → Z) where
  toFun v i := unpack Z hk (leftCoeff B l y b i.1 v) i.2
  map_add' := by intro v w; funext i; simp
  map_smul' := by intro c v; funext i; simp

theorem raised (hl : Function.Injective l) (e : Fin t) :
    raise Z hk (fun i => quot B l y b t hk f (e,i)) = leftCoeff B l y b e f := by
  have h := LinearMap.mem_ker.mpr (zero_trace B l y b f hl e)
  rw [division hk] at h
  obtain ⟨v,hv⟩ := h
  change raise Z hk (unpack Z hk (leftCoeff B l y b e f)) = _
  rw [← hv,unpack_raise]

theorem factor (hl : Function.Injective l) (e : Fin t) (r s : A k) :
    ∑ j : Fin k, l s ^ j.val * (f.val (.inl (j,e))).eval (l r) =
      (l r + l s) * ∑ i : BoxIndex k, quot B l y b t hk f (e,i) *
        l r ^ i.1.val * l s ^ i.2.val := by
  rw [← entry,← raised B l y b f hk hl]
  simp only [raise,LinearMap.coe_mk,AddHom.coe_mk,Finset.sum_apply,Pi.add_apply,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [add_mul,sum_add_distrib,Pi.single_apply,ite_mul,zero_mul,sum_ite_eq',
    mem_univ,if_true,rx,ry,pow_succ]
  ring

#print axioms factor
end
end Harborth.ThreeOdd47.PDiv
