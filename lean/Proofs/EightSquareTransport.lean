import SevenColumnDefs
import SevenDivideDeriv
import EightDefs
namespace Harborth.EvenStage.Eight.Square
open Harborth.Paper1 Harborth.Paper2 Harborth.PoleCoefficients Finset
open Harborth.BasePaper.Spoke.Seven
noncomputable section
variable {K : Type} [Field K] {m : ℕ}
set_option maxHeartbeats 900000

variable (D : Data K (2*m+1) 8) (J : Arr K m)
def path (p q k l : ℕ) :=
  D.quad D.lift (fun u s v y => eval J u s v y * u^p * v^q * s^k * y^l)

def both (p q k l : ℕ) := path D J p q k l + path D J p q l k

variable [CharP K 2]
variable (fit : Fits D J) (adj : Adjacency D.matrix)
  (tr : D.ColumnTrace (n:=4) adj (eval J))
  (F : Fin 8 → Tri K (2*m+1))
  (fac : ∀ i x y, eval J (D.u i) x (D.u i) y = (x+y) * Tri.value (F i) x y)
include fit tr fac
omit tr fac in
lemma move (c p q k l : ℕ) (hc : c ≤ 2) (hp : p+c < 4) (hq : q < 4+c)
    (hk : k+c ≤ m+1) (hl : l+c ≤ m+1) :
    both D J (p+1) q k l = both D J p (q+1) k l := by
  let f (a b : ℕ) := path D J (p+1) q a b + path D J p (q+1) a b
  have eq : f k l = f l k := by
    apply shift_symmetry (d:=m+1-c) _ (by omega) (by omega)
    intro a ha b hb
    rw [← sub_eq_zero,CharTwo.sub_eq_add,← fit.keys c hc p q a b hp hq (by omega) (by omega)]
    simp only [f,path,← map_add]
    congr 1
    funext u s v y
    simp only [Pi.add_apply,pow_succ]; ring
  rw [← sub_eq_zero,CharTwo.sub_eq_add]
  unfold both
  rw [add_add_add_comm,show path D J (p+1) q k l + path D J p (q+1) k l = f l k from eq]
  exact CharTwo.add_self_eq_zero _

omit fit in
lemma trace_eq (p q k l : ℕ) (hp : p ≤ 4) (hq : q < 4) (hk : k ≤ m) (hl : l < m) :
    Z (columnTour (d:=4) D adj) D.u D.x (fun i => Tri.value (F i)) k l (p+q) =
      both D J p q k l := by
  rw [tr _ (by simpa only [CharTwo.sub_eq_add] using fac) p q k l hp hq hk hl,both,path,path,← map_add]
  congr 1
  funext u s v y
  simp only [Pi.add_apply]; ring

lemma low (t k l : ℕ) (ht : t < 8) (hk : k < m) (hl : l < m) :
    ∃ p q, p ≤ 1 ∧ q ≤ 6 ∧ p+q=t ∧
      Z (columnTour (d:=4) D adj) D.u D.x (fun i => Tri.value (F i)) k l t = both D J p q k l := by
  have go (p q : ℕ) (hp : p ≤ 4) (hpn : p = 0 → q ≤ 6) (hs : p+q=t) :
      ∃ i j, i ≤ 1 ∧ j ≤ 6 ∧ i+j=t ∧ both D J p q k l = both D J i j k l := by
    induction p generalizing q with
    | zero => exact ⟨0,q,by omega,hpn rfl,hs,rfl⟩
    | succ p ih =>
      by_cases e : p=0
      · exact ⟨p+1,q,by omega,by omega,hs,rfl⟩
      rw [move D J fit (3-p) p q k l (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact ih (q+1) (by omega) (by omega) (by omega)
  have eq := trace_eq D J adj tr F fac (t-3) (min t 3) k l (by omega) (by omega) hk.le hl
  rw [show t-3+min t 3=t by omega] at eq
  rw [eq]
  exact go _ _ (by omega) (by omega) (by omega)

lemma high (p q l : ℕ) (hp : p ≤ 1) (hq : q ≤ 5) (hl : l < m) :
    Z (columnTour (d:=4) D adj) D.u D.x (fun i => Tri.value (F i)) m l (p+q) =
      both D J p q m l := by
  by_cases h : q < 4
  · exact trace_eq D J adj tr F fac _ _ _ _ (by omega) h le_rfl hl
  have eq := trace_eq D J adj tr F fac (p+q-3) 3 m l (by omega) (by omega) le_rfl hl
  rw [Nat.sub_add_cancel (by omega)] at eq
  rw [eq]
  interval_cases q
  · rw [show p+4-3=p+1 by omega]
    exact move D J fit 0 p 3 m l (by omega) (by omega) (by omega) (by omega) (by omega)
  · rw [show p+5-3=p+1+1 by omega,
      move D J fit 0 (p+1) 3 m l (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact move D J fit 1 p 4 m l (by omega) (by omega) (by omega) (by omega) (by omega)

end
end Harborth.EvenStage.Eight.Square

