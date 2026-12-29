import PencilWitness
namespace Harborth.BasePaper.Pencil
open Harborth.Upper
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {l m n a b c d p : ℕ}
    (L : Nodes K l m n) (D : TripArc.Stars l m n)

lemma exterior_inj (R : Restriction K d p) (inj : Function.Injective R.idx)
    (unit : ∀ i, R.factor i = 1) (f) (eq : resAlt R f = 0) : f = 0 := by
  have van (x y) : pairing (hollow K d f) x y = 0 := by
    let lift (u : Fin d → K) := Function.extend R.idx u (fun _ => 0)
    have e (u : Fin d → K) : (fun i => R.factor i * lift u (R.idx i)) = u := by
      funext i
      simp [lift,inj.extend_apply,unit]
    have h := resAlt_eq R f (lift x) (lift y)
    rw [eq,e,e] at h
    simpa [pairing] using h.symm
  funext q
  obtain ⟨j,i⟩ := q
  let k : Fin d := ⟨i.val,lt_trans i.isLt j.isLt⟩
  have h := van (Pi.single k 1) (Pi.single j 1)
  simp [pairing,Pi.single_apply,mul_ite] at h
  simp only [hollow,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,dif_pos (show k.val < j.val from i.isLt),dif_neg (show ¬j.val < k.val from not_lt.mpr i.isLt.le),add_zero] at h; exact h

/-- Multiplication by X raises the radial lower bound by one. -/
def liftMon (u : Mon a b c) : Mon a b (c+1) :=
  ⟨(⟨r u+1,by have : r u < b+c+1 := u.val.1.isLt; omega⟩,
    ⟨s u,by have : s u < a+c+1 := u.val.2.isLt; omega⟩),by
    change c+1 ≤ r u+1+s u ∧ r u+1+s u ≤ a+b+(c+1)
    have h : c ≤ r u+s u ∧ r u+s u ≤ a+b+c := u.property
    omega⟩

lemma lift_inj : Function.Injective (@liftMon a b c) := by
  intro x y h
  have hr : r x + 1 = r y + 1 := congrArg r h
  have hs : s x = s y := congrArg (@s a b (c+1)) h
  exact Subtype.ext (Prod.ext (Fin.ext (Nat.add_right_cancel hr)) (Fin.ext hs))

def liftRes (K : Type) [Field K] (a b c : ℕ) : Restriction K (h a b c) (h a b (c+1)) :=
  ⟨fun i => (monIdx a b (c+1)).symm (liftMon (monIdx a b c i)),fun _ => 1⟩

lemma lift_eval (f : AltIndex (h a b c) → K) (e d) :
    atPair L a b (c+1) (resAlt (liftRes K a b c) f) e d =
      (point L e).1 * (point L d).1 * atPair L a b c f e d := by
  rw [atPair,resAlt_eq,atPair]
  simp only [pairing,liftRes,one_mul,row,Equiv.apply_symm_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [ev,liftMon,r,s,pow_succ]; ring

theorem Joint.of_raise (kp : Joint L D a b (c+1)) : Joint L D a b c := by
  intro f h1 h2
  apply exterior_inj (liftRes K a b c)
    ((monIdx a b (c+1)).symm.injective.comp (lift_inj.comp (monIdx a b c).injective)) (fun _ => rfl)
  apply kp
  · intro e d h
    rw [lift_eval,h1 e d h,mul_zero]
  · funext i
    change atPair L _ _ _ _ _ _ = 0
    rw [lift_eval]
    exact mul_eq_zero_of_right _ (congrFun h2 i)

#print axioms Joint.of_raise
end
end Harborth.BasePaper.Pencil
