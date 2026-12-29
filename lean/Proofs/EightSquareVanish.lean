import EightSquarePath
namespace Harborth.EvenStage.Eight.Square
open Harborth.Paper1 Harborth.Paper2 Harborth.PoleCoefficients Finset
open Harborth.BasePaper.Spoke.Seven
noncomputable section
variable {K : Type} [Field K] {m : ℕ}
set_option maxHeartbeats 900000

variable (D : Data K (2*m+1) 8) (J : Arr K m)
variable (r : Fin (2*m+1)) (t : Fin 8)
    (hlift : D.lift = lift D.matrix (root r t))
variable [CharP K 2]
variable (fit : Fits D J) (adj : Adjacency D.matrix)
  (tr : D.ColumnTrace (n:=4) adj (eval J))
  (F : Fin 8 → Tri K (2*m+1))
  (fac : ∀ i x y, eval J (D.u i) x (D.u i) y = (x+y) * Tri.value (F i) x y)
include fit tr fac
variable (hm : 4 ≤ m) (T : Finset (Fin 8)) (ht : T.card ≤ 5)
  (ga : GaugeAt D r T (primary J))
  (em : emom D (fun a i j => D.bit r i a j) (primary J))
include hlift hm ga ht em

lemma vanish (k l : ℕ) (hk : k < m) (hl : l < m) (i : Fin 8) (hi : i ∉ T) :
    response (columnTour (d:=4) D adj i) D.x (Tri.value (F i)) k l = 0 := by
  obtain ⟨N,out,eq⟩ := gauge_moments (by omega) ga ht em
  let B (a b : ℕ) (j : Fin 8) := if a+1=m then lagrangeWeight D.u j * N j b else 0
  have small (p q a b : ℕ) (hp : p ≤ 1) (hq : q ≤ 6) (ha : a < m) (hb : b < m) :
      path D J p q a b = ∑ j, B a b j * D.u j ^ (p+q) := by
    rw [path_low D J r t hlift hm fit p q a b hp ha]
    split
    · rename_i e
      rw [eq p q b hp hq (by omega)]
      exact sum_congr rfl fun j _ => by simp only [B,if_pos e]; ring
    · rename_i e; simp [B,e]
  let X j := lagWt D.u j ^ 2 * response (columnTour (d:=4) D adj j) D.x
      (Tri.value (F j)) k l
  have zero : (fun j => X j - (B k l j + B l k j)) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero D.hu
    intro n
    obtain ⟨p,q,hp,hq,e,z⟩ := low D J fit adj tr F fac n.val k l n.isLt hk hl
    rw [both,small p q k l hp hq hk hl,small p q l k hp hq hl hk,e] at z
    simp only [sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,sub_eq_zero]
    exact z
  have ne : lagWt D.u i ≠ 0 := by rw [lagWt_eq_lagrangeWeight]; exact lagrangeWeight_ne_zero D.hu i
  have z : X i = 0 := by simpa [B,out i hi] using congrFun zero i
  exact (mul_eq_zero.mp z).resolve_left (pow_ne_zero 2 ne)

lemma quotient (ind : D.JointIndependent)
    (sym : ∀ i, Tri.Sym (F i)) (bd : ∀ i, Tri.Bound (F i))
    (wd : ∀ i, Tri.Width (m+1) (F i)) (i : Fin 8) (hi : i ∉ T) :
    Tri.Quot (2*m+1) m (Tri.value (F i)) := by
  have ix : Tri.Independent D.x := by
    intro j
    obtain ⟨δ,h,_⟩ := ind (fun a => if j=a then 1 else 0) 0
    exact ⟨δ,h⟩
  have z := odd_alternating D.hx ix (sym i) (bd i) (columnTour (d:=4) D adj i)
    (fun k hk => vanish D J r t hlift fit adj tr F fac hm T ht ga em k k hk hk i hi)
  exact Tri.divide (sym i) (bd i) (wd i)
    (Tri.diagonal_coeff D.hx (sym i) (columnTour (d:=4) D adj i) z)

end
end Harborth.EvenStage.Eight.Square

