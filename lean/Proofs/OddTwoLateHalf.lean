import OddTwoLateHorizontal
import OddTwoLateLow
import OddTwoTrace

namespace Harborth.EvenStage.OddTwo.Late
open Harborth.PoleCoefficients Finset
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d i : ℕ} {J B : Arr K a d}
variable (D : Data K (2*a+1) (2*d)) (r : Fin (2*a+1)) (c : Fin (2*d))
set_option maxHeartbeats 1400000

lemma closed_of_common (adj : Adjacency D.matrix)
    (tr : D.RowTrace (a:=a) adj (eval J)) (z : common D J) : Closed D J := by
  intro p q k l hp hq hk hl
  have e := tr (fun _ _ _ => 0) (by intros; rw [z _ _ _,mul_zero]) p q k l hp hq hk hl
  simpa only [Z,response,mul_zero,zero_mul,sum_const_zero] using e.symm

omit [CharP K 2] in
lemma Closed.sq {D : Data K (2*a+1) (2*d)} (cl : Closed D J) : square D J := by
  intro p k l hp hk hl
  refine Eq.trans ?_ (cl (p+1) p k l hp hp hk hl)
  unfold E
  congr 1
  funext u s v y
  rw [pow_succ,pow_succ]
  ring

lemma keys (ha : 3 ≤ a) (hd : 3 ≤ d) (cp : cap (i+1) B)
    (dv : div J B) (bx : Boxes D r c B)
    (old : i=0 → Fits (D.along (root r c)) J)
    (sq : square (D.along (root r c)) J)
    (p q k l) (h : B p q k l ≠ 0) (ord : p.val ≤ q.val) :
    E (D.along (root r c)) J p.val q.val k.val l.val = 0 := by
  have b := cp p q k l h
  simp only [bounds,Cap,Side] at b
  by_cases eq : p.val = q.val
  · rw [eq]
    exact sq _ _ _ (by omega) (by omega) (by omega)
  have run (x y : ℕ) (hx : x ≤ k.val) (tot : x+y=k.val+l.val)
      (hy : y ≤ a) : E (D.along (root r c)) J p.val q.val x y = 0 := by
    induction x generalizing y with
    | zero =>
      exact horizontal D r c hd cp dv bx (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
    | succ x ih =>
      by_cases low : x+1+2 ≤ a+i
      · exact horizontal D r c hd cp dv bx (by omega) low (by omega) (by omega)
          (by omega) (by omega)
      have z := initial _ (old (by omega)) (p:=p.val) (q:=q.val) (k:=x) (l:=y)
        (by omega) (by omega) (by omega) hy
      rw [ih (y+1) (by omega) (by omega) (by omega),add_zero] at z
      exact z
  exact run _ _ le_rfl rfl (by omega)

lemma trace_next (ha : 3 ≤ a) (hd : 3 ≤ d) (ho : orthogonal D.matrix)
    (adj : Adjacency D.matrix) (ind : D.JointIndependent) (cp : cap (i+1) B)
    (alt : OrderOne.Shift.Alt4 B) (cr : cross D B)
    (dv : div J B) (bx : Boxes D r c B)
    (old : i=0 → Fits (D.along (root r c)) J)
    (sq : square (D.along (root r c)) J) :
    (D.along (root r c)).RowTrace (a:=a) adj (eval B) := by
  let A := D.along (root r c)
  have supp (f g e h) (ne : B f g e h ≠ 0) : SimpleCap a d f.val g.val e.val h.val := by
    have b := cp f g e h ne
    simp only [bounds,Cap,Side] at b
    unfold SimpleCap
    omega
  have key (f g e h) (ne : B f g e h ≠ 0) :
      functional A (eval B) (mono f.val e.val g.val h.val) = 0 ∨
      functional A (eval B) (mono g.val h.val f.val e.val) = 0 := by
    rw [functional_eq,functional_eq]
    have eq (p q k l : ℕ) : A.quad A.lift
        (fun u s v y => (u+v)*(s+y)*eval B u s v y*u^p*v^q*s^k*y^l) = E A J p q k l := by
      unfold E
      congr 1
      funext u s v y
      rw [dv u s v y]
      ring
    rw [eq,eq]
    rcases le_total f.val g.val with l|l
    · exact Or.inl (keys D r c ha hd cp dv bx old sq _ _ _ _ ne l)
    · exact Or.inr (keys D r c ha hd cp dv bx old sq g f h e (by rw [alt.1]; exact ne) l)
  obtain ⟨N,h,prod,zero⟩ := half_of_keys (D:=A) (J:=B) alt supp key
  exact trace_of_half A ind ho adj (path_root r c) rfl (D.root_binary r c) h prod cr zero

#print axioms trace_next
end
end Harborth.EvenStage.OddTwo.Late
