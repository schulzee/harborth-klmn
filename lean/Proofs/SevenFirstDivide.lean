import SevenFirstTransport
import SevenTraceDefs
namespace Harborth.BasePaper.Spoke.Seven
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage Harborth.ResidueDouble
open Harborth.PoleCoefficients Finset
noncomputable section
variable {K : Type} [Field K] {d n : ℕ}

variable [CharP K 2]
variable (D : Data K 7 (2*d)) (C : Coeff K 3 d 2)
variable (A : Horiz K d) (r : Fin 7)
  (splitD : ∀ a i b j, D.lift a i b j = A a b j + D.matrix r i b j)
  (hd : 5 ≤ d) (deg : ∀ v, Deg (d-3) (fun u => topH C u v))
variable (keys : D.Keys 1 C)

lemma first_div (a : Fin 7) :
    Tri.Quot (2*d) d (fun u v => eval C u (D.x a) v (D.x a)) := by
  unfold eval
  apply Tri.quot_sum (fun z u v => C z * alt z u (D.x a) v (D.x a))
  intro z
  have hz := support z
  have h := z.property.1
  have q := (Tri.quot_basis (K:=K) (n:=2*d) (b:=d)
    z.val.2.1.val z.val.1.1.val (by omega) (by omega) (by omega)).scale
    (C z * D.x a ^ z.val.1.2.val * D.x a ^ z.val.2.2.val)
  convert q using 1
  funext u v
  simp only [alt,EvenStage.term,CharTwo.sub_eq_add]
  ring

variable (adj : Adjacency D.matrix)
  (tr : D.RowTrace (a:=3) adj (eval C))
  (F : Fin 7 → Tri K (2*d))
  (fac : ∀ a u v, eval C u (D.x a) v (D.x a) = (u+v) * Tri.value (F a) u v)
include tr fac
lemma z_eq (p q k l : ℕ) (hp : p < d) (hq : q < d) (hk : k ≤ 3) (hl : l ≤ 3) :
    Z (D.tournaments adj) D.x D.u (fun a => Tri.value (F a)) p q (k+l) =
      term D C p q k l + term D C q p k l := by
  rw [tr _ (by simpa only [CharTwo.sub_eq_add] using fac) p q k l hp.le hq hk hl,
    term,term,← map_add]
  congr 1
  funext u s v y
  simp only [Pi.add_apply]; ring

lemma local_test (p q : ℕ) (hp : p < d) (hq : q < d)
    (hz : ∀ k l, k ≤ 3 → l ≤ 3 → term D C p q k l + term D C q p k l = 0)
    (a : Fin 7) : response (D.tournaments adj a) D.u (Tri.value (F a)) p q = 0 := by
  have E : (fun b => lagWt D.x b ^ 2 * response (D.tournaments adj b) D.u
      (Tri.value (F b)) p q) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero D.hx
    intro i
    have eq := z_eq D C adj tr F fac p q (i.val-3) (min i.val 3) hp hq (by omega) (by omega)
    rw [hz _ _ (by omega) (by omega),show i.val-3+min i.val 3 = i.val by omega] at eq
    exact eq
  have ne : lagWt D.x a ≠ 0 := by rw [lagWt_eq_lagrangeWeight]; exact lagrangeWeight_ne_zero D.hx a
  exact (mul_eq_zero.mp (congrFun E a)).resolve_left (pow_ne_zero 2 ne)

include hd in
lemma second_div (ind : Tri.Independent D.u) (a : Fin 7) (hf : Tri.Sym (F a))
    (hb : Tri.Bound (F a)) (hw : Tri.Width d (F a)) :
    Tri.Quot (2*d) (d-1) (Tri.value (F a)) := by
  have z := Tri.alternating D.hu (by omega) ind hf hb (D.tournaments adj a)
    (fun i hi => local_test D C adj tr F fac i i hi hi
      (fun _ _ _ _ => CharTwo.add_self_eq_zero _) a)
  exact Tri.divide hf hb (by rw [Nat.sub_add_cancel (by omega)]; exact hw)
    (Tri.diagonal_coeff D.hu hf (D.tournaments adj a) z)

include hd deg keys splitD in
lemma rect_zero (p q : ℕ) (hp : p+1 < d) (hq : q+1 < d) (a : Fin 7) :
    response (D.tournaments adj a) D.u (Tri.value (F a)) p q = 0 :=
  local_test D C adj tr F fac p q (by omega) (by omega)
    (fun k l => pair_zero D C A r splitD hd deg keys p q k l hp hq) a

end
end Harborth.BasePaper.Spoke.Seven

