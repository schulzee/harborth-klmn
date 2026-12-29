import OddTwoLateDefs
import SevenRowSlice

/-! Card #119. Division by the row difference directly from the grid.
The two witnesses control the mixed bounds in both orientations. -/
namespace Harborth.EvenStage.OddTwo.Late
open Harborth.BasePaper.Spoke Extract Seven Finset
noncomputable section
variable {K : Type} [Field K] {a d i : ℕ} {J : Arr K a d}
set_option maxHeartbeats 1800000


lemma box_eval (J : Arr K a d) (u s v y : K) :
    OddTwo.eval J u s v y = Extract.val J u s v y := by
  simp only [OddTwo.eval,OrderOne.Shift.val,Extract.val]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by ring

variable [CharP K 2] [Infinite K]

lemma slice_symm {A B : Box K (d+2) (a+2)} (sy : Symm A)
    (eq : ∀ u s v y, Extract.val A u s v y = (s+y)*Extract.val B u s v y) : Symm B := by
  have h : B - flipBox B = 0 := by
    apply val_off
    intro u s v y _ ne
    have t : Extract.val B u s v y = Extract.val (flipBox B) u s v y := by
      rw [flip_eval]
      apply mul_left_cancel₀ (add_ne ne)
      rw [← eq,add_comm s y,← eq,← flip_eval A]
      rw [show flipBox A = A from funext fun f => funext fun g =>
        funext fun e => funext fun h => (sy f g e h).symm]
    simpa only [Extract.val, Pi.sub_apply,sub_mul,Finset.sum_sub_distrib] using sub_eq_zero.mpr t
  have z := sub_eq_zero.mp h
  exact fun f g e h => congrFun (congrFun (congrFun (congrFun z f) g) e) h

private lemma side_reach {f g e h r t k l : ℕ}
    (big : Side a d f g r t) (other : Side a d f g k l)
    (hr : e ≤ r) (hl : h ≤ l) (tot : e+h ≤ r+t) : Side a d f g e h := by
  dsimp [Side] at *
  omega

lemma bounds_step {f g e h r t k l : ℕ}
    (big : bounds a d i f g r t) (other : bounds a d i f g k l)
    (hr : e+1 ≤ r) (hl : h+1 ≤ l)
    (tot : r+t=e+h+1) (tot' : k+l=e+h+1) :
    bounds a d (i+1) f g e h := by
  obtain ⟨br,bt,⟨sum,fr,gr⟩,_⟩ := big
  obtain ⟨bk,bl,_,⟨_,fk,gk⟩⟩ := other
  -- The first and last constraints can require opposite witnesses.
  exact ⟨by omega,by omega,
    ⟨by omega,side_reach fr fk (by omega) (by omega) (by omega),
      side_reach gk gr (by omega) (by omega) (by omega)⟩,
    ⟨by omega,side_reach fr fk (by omega) (by omega) (by omega),
      side_reach gk gr (by omega) (by omega) (by omega)⟩⟩

theorem divide (D : Data K (2*a+1) (2*d)) (_ha : 3 ≤ a) (hd : 3 ≤ d)
    {i : ℕ} {J : Arr K a d} (c : cap i J) (sy : sym J) (z : common D J) :
    ∃ B, div J B ∧ cap (i+1) B ∧ sym B := by
  have step (f g : Fin (d+2)) :
      ∃ B : Slice K (a+2), Step (padSlice (J f g)) B := by
    apply Extract.divide _ D.hx (by omega)
    · intro r t ne
      obtain ⟨p,q,hp,hq,nz⟩ := pad_hit ne
      have := (c f g p q nz).2.2.1.1
      omega
    intro r
    rw [pad_eval]
    refine both D.hu (by omega : d+2 ≤ 2*d)
      (A:=fun f g => at2 (J f g) (D.x r) (D.x r)) ?_ f g
    intro p q
    rw [← Extract.rows,← box_eval]
    exact z _ _ _
  choose B hB using step
  have eq (u s v y : K) : Extract.val J u s v y = (s+y)*Extract.val B u s v y := by
    rw [Extract.rows,Extract.rows,at2,at2]
    simp only [mul_sum]
    refine sum_congr rfl fun f _ => sum_congr rfl fun g _ => ?_
    rw [← pad_eval (J f g),(hB f g).eval]
    ring
  refine ⟨B,?_,?_,slice_symm (a:=a) (d:=d) sy eq⟩
  · intro u s v y
    rw [box_eval,box_eval,eq]
  intro f g e h ne
  obtain ⟨⟨p,q,hp,hq,nz⟩,⟨r,t,hr,ht,nw⟩⟩ := (hB f g).reach ne
  obtain ⟨p',q',hp',hq',nz'⟩ := pad_hit nz
  obtain ⟨r',t',hr',ht',nw'⟩ := pad_hit nw
  exact bounds_step (c f g p' q' nz') (c f g r' t' nw') (by omega) (by omega)
    (by omega) (by omega)

#print axioms divide

end
end Harborth.EvenStage.OddTwo.Late

