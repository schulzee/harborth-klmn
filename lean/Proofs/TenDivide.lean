import TenFirstPad
import TenSecondDefs

/-! K567 §12.3. Divide the common row discrepancy, with a witness at
each endpoint of a row antidiagonal for both mixed degree bounds. -/
namespace Harborth.EvenStage.Ten
open Harborth.BasePaper.Spoke Finset
noncomputable section
variable {K : Type} [Field K] {D : Data K 9 10} {J B : Arr K}
set_option maxHeartbeats 1800000

def rowPad (B : Extract.Box K 7 5) : Arr K := fun i j k l =>
  if t : k.val < 5 ∧ l.val < 5 then B i j ⟨k.val,t.1⟩ ⟨l.val,t.2⟩ else 0

lemma eval_rowPad (B : Extract.Box K 7 5) (u s v y : K) :
    eval (rowPad B) u s v y = Extract.val B u s v y := by
  rw [eval_extract]
  unfold Extract.val
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [Fin.sum_univ_castSucc]
  simp only [rowPad,Fin.val_last,lt_self_iff_false,Fin.val_castSucc,false_and,dif_neg,
    not_false_eq_true,zero_mul,sum_const_zero,add_zero]
  refine sum_congr rfl fun k _ => ?_
  rw [Fin.sum_univ_castSucc]
  simp [k.isLt]

lemma Divided.sym [Infinite K] [CharP K 2] (d : Divided J B)
    (sym : ∀ i j k l, J i j k l = J j i l k) :
    ∀ i j k l, B i j k l = B j i l k := by
  unfold Divided at d
  simp only [eval_extract] at d
  have flip : Extract.flipBox (m:=7) (n:=6) J = J :=
    funext fun i => funext fun j => funext fun k => funext fun l => (sym i j k l).symm
  have h : B - Extract.flipBox (m:=7) (n:=6) B = 0 := by
    apply Extract.val_off
    intro u s v y _ sy
    have t : Extract.val B u s v y = Extract.val (Extract.flipBox B) u s v y := by
      rw [Extract.flip_eval]
      apply mul_left_cancel₀ (Extract.add_ne sy)
      rw [← d,add_comm s y,← d,← Extract.flip_eval J,flip]
    simpa only [Extract.val,Pi.sub_apply,sub_mul,sum_sub_distrib] using sub_eq_zero.mpr t
  have z := sub_eq_zero.mp h
  exact fun f g e h => congrFun (congrFun (congrFun (congrFun z f) g) e) h

lemma Divided.cross [CharP K 2] (d : Divided J B) (fit : Fits D J)
    (p i q j) (np : p ≠ q) (ni : i ≠ j) (bit : D.bit p i q j = true) :
    eval B (D.u i) (D.x p) (D.u j) (D.x q) = 0 := by
  have h := fit.cross p i q j np ni bit
  rw [d] at h
  exact (mul_eq_zero.mp h).resolve_left (Extract.add_ne (D.hx.ne np))

theorem divide [Infinite K] [CharP K 2] (fit : Fits D J) (ng : NoG J)
    (z : ∀ a u v, eval J u (D.x a) v (D.x a) = 0) :
    ∃ B : Arr K, Divided J B ∧ NextCap B ∧ (∀ i j k l, B i j k l = B j i l k) := by
  have div (f g : Fin 7) : ∃ A : Extract.Slice K 5, Extract.Step (J f g) A := by
    apply Extract.divide _ D.hx (by decide)
    · intro e h nz
      have := fit.cap f g e h nz
      unfold Cap at this
      omega
    intro i
    apply Extract.both D.hu (show 7 ≤ 10 by decide)
      (A:=fun a b => Extract.at2 (J a b) (D.x i) (D.x i)) _ f g
    intro p q
    rw [← Extract.rows,← eval_extract]
    exact z i _ _
  choose A step using div
  have eq : Divided J (rowPad A) := by
    intro u s v y
    rw [eval_extract,eval_rowPad,Extract.row_step step]
  refine ⟨rowPad A,eq,?_,eq.sym fit.alt.1⟩
  intro i j k l ne
  unfold rowPad at ne
  split at ne
  next ok =>
    obtain ⟨⟨p,q,_,_,nz⟩,⟨s,t,_,_,nz'⟩⟩ := (step i j).reach
      (i:=⟨k.val,ok.1⟩) (j:=⟨l.val,ok.2⟩) ne
    have c := fit.cap _ _ _ _ nz
    have c' := fit.cap _ _ _ _ nz'
    have ni : i.val ≤ 5 := by by_contra hi; exact nz (ng i j p q (by omega))
    have nj : j.val ≤ 5 := by by_contra hj; exact nz (by rw [fit.alt.1]; exact ng j i q p (by omega))
    unfold Cap at c c'
    simp only at *
    omega
  contradiction
open Harborth.ParallelSmallOdd
lemma stripSeries (J : Arr K) (u s v y : K) :
    eval J u s v y = series (fun e : Fin 7 => colStrip J e.val s v y) u := by
  unfold eval OrderOne.Shift.val series colStrip
  simp only [smul_eq_mul,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_eq_single_of_mem (⟨i.val,i.isLt⟩ : Fin 7) (mem_univ _)]
  · simp; ring
  intro e _ ne
  rw [if_neg (by intro eq; exact ne (Fin.ext eq.symm)),mul_zero]

lemma Divided.col [Infinite K] (d : Divided J B) (s v y : K) :
    colStrip J 5 s v y = (s+y)*colStrip B 5 s v y := by
  let x (i : Fin 7) := Infinite.natEmbedding K i.val
  have hx : Function.Injective x := (Infinite.natEmbedding K).injective.comp Fin.val_injective
  apply sub_eq_zero.mp
  apply series_inj hx le_rfl (c:=fun e : Fin 7 =>
    colStrip J e.val s v y - (s+y)*colStrip B e.val s v y) _ 5
  intro i
  have h := d (x i) s v y
  rw [stripSeries,stripSeries] at h
  simp only [series,smul_eq_mul,mul_sum] at h
  simp only [series,smul_eq_mul,mul_sub,sum_sub_distrib]
  rw [h]
  exact sub_eq_zero.mpr (sum_congr rfl fun _ _ => by ring)

lemma Divided.strip [Infinite K] [CharP K 2] {Q : K → K → K} (d : Divided J B)
    (h : ∀ s v y, colStrip J 5 s v y = (s+y)*Q s v) :
    ∀ s v y, colStrip B 5 s v y = Q s v := by
  intro s v y
  let P : Polynomial K := ∑ i, ∑ j, ∑ k, ∑ l,
    if i.val = 5 then Polynomial.C (B i j k l * s^k.val * v^j.val) * Polynomial.X^l.val else 0
  have ev (w : K) : P.eval w = colStrip B 5 s v w := by
    simp only [P,Polynomial.eval_finsetSum,colStrip]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by split <;> simp
  have eq : P = Polynomial.C (Q s v) := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.finite_singleton s).infinite_compl.mono
    intro w hw
    change P.eval w = _
    rw [ev,Polynomial.eval_C]
    apply mul_left_cancel₀ (Extract.add_ne (show s ≠ w from Ne.symm hw))
    rw [← d.col,h]
  rw [← ev,eq,Polynomial.eval_C]

#print axioms divide
#print axioms Divided.strip
end
end Harborth.EvenStage.Ten

