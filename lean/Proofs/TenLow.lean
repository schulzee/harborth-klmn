import TenLowShift
namespace Harborth.EvenStage.Ten
open Harborth.Paper1 Harborth.Paper2 Harborth.PoleCoefficients
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {m n : ℕ}

omit [CharP K 2] in
lemma invertLow (x : Fin m → K) (hx : Function.Injective x) (u : Fin n → K)
    (T : Fin m → Tournament (Fin n)) (Q : Fin m → K → K → K) (p q : ℕ)
    (z : ∀ t, t < m → Z T x u Q p q t = 0) (i : Fin m) :
    response (T i) u (Q i) p q = 0 := by
  have e : (fun b => lagWt x b ^ 2 * response (T b) u (Q b) p q) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hx
    exact fun j => z j.val j.isLt
  have nz : lagWt x i ≠ 0 := by
    rw [lagWt_eq_lagrangeWeight]
    exact lagrangeWeight_ne_zero hx i
  exact (mul_eq_zero.mp (congrFun e i)).resolve_left (pow_ne_zero 2 nz)

variable (D : Data K 9 10) (adj : Adjacency D.matrix) {W : Func K}

lemma row_sym (trace : D.RowTrace (a:=4) (d:=5) adj W)
    (F : Row → K → K → K) (hF : ∀ a x y, W x (D.x a) y (D.x a) = (x+y)*F a x y)
    (a : Row) (p q : ℕ) (hp : p ≤ 4) (hq : q ≤ 4)
    (sym : ∀ k l : ℕ, k ≤ 4 → l ≤ 4 → rawTest D W p q k l = rawTest D W q p k l) :
    response (D.tournaments adj a) D.u (F a) p q = 0 := by
  apply invertLow D.x D.hx D.u _ F p q _ a
  intro t ht
  let k := min 4 t
  let l := t-4
  have hk : k ≤ 4 := min_le_left _ _
  have hl : l ≤ 4 := by unfold l; omega
  rw [show t=k+l by unfold k l; omega,trace F (by simpa only [CharTwo.sub_eq_add] using hF)
    p q k l (by omega) (by omega) hk hl]
  have h : rawTest D W p q k l + rawTest D W q p k l = 0 := by
    rw [sym k l hk hl,CharTwo.add_self_eq_zero]
  refine Eq.trans ?_ h
  rw [rawTest,rawTest,← map_add]
  congr 1; funext u s v y; simp only [Pi.add_apply]; ring

lemma col_sym (trace : D.ColumnTrace (m:=4) (n:=5) adj W)
    (F : Col → K → K → K) (hF : ∀ i s y, W (D.u i) s (D.u i) y = (s+y)*F i s y)
    (i : Col) (k l : ℕ) (hk : k ≤ 3) (hl : l ≤ 3)
    (sym : ∀ p q : ℕ, p ≤ 5 → q ≤ 4 → rawTest D W p q k l = rawTest D W p q l k) :
    response (columnTour (a:=4) (d:=5) D adj i) D.x (F i) k l = 0 := by
  apply invertLow D.u D.hu D.x _ F k l _ i
  intro t ht
  let p := min 5 t
  let q := t-5
  have hp : p ≤ 5 := min_le_left _ _
  have hq : q ≤ 4 := by unfold q; omega
  rw [show t=p+q by unfold p q; omega,trace F (by simpa only [CharTwo.sub_eq_add] using hF)
    p q k l hp (by omega) (by omega) (by omega)]
  have h : rawTest D W p q k l + rawTest D W p q l k = 0 := by
    rw [sym p q hp hq,CharTwo.add_self_eq_zero]
  refine Eq.trans ?_ h
  rw [rawTest,rawTest,← map_add]
  congr 1; funext u s v y; simp only [Pi.add_apply]; ring

theorem low_Z_diag (trace : D.RowTrace (a:=4) (d:=5) adj W)
    (F : Row → K → K → K) (hF : ∀ a x y, W x (D.x a) y (D.x a) = (x+y)*F a x y)
    (a : Row) (p : ℕ) (hp : p ≤ 4) :
    response (D.tournaments adj a) D.u (F a) p p = 0 :=
  row_sym D adj trace F hF a p p hp hp (fun _ _ _ _ => rfl)

theorem low_W_diag (trace : D.ColumnTrace (m:=4) (n:=5) adj W)
    (F : Col → K → K → K) (hF : ∀ i s y, W (D.u i) s (D.u i) y = (s+y)*F i s y)
    (i : Col) (p : ℕ) (hp : p ≤ 3) :
    response (columnTour (a:=4) (d:=5) D adj i) D.x (F i) p p = 0 :=
  col_sym D adj trace F hF i p p hp hp (fun _ _ _ _ => rfl)

theorem row_low (trace : D.RowTrace (a:=4) (d:=5) adj W)
    (zero : ∀ p q k l : ℕ, p ≤ 2 → q ≤ 2 → k ≤ 4 → l ≤ 4 →
      D.quad D.lift (fun u s v y => (u+v)*W u s v y*u^p*v^q*s^k*y^l) = 0)
    (F : Row → K → K → K) (hF : ∀ a x y, W x (D.x a) y (D.x a) = (x+y)*F a x y)
    (a : Row) (p q : ℕ) (hp : p ≤ 3) (hq : q ≤ 3) :
    response (D.tournaments adj a) D.u (F a) p q = 0 := by
  apply row_sym D adj trace F hF a p q (by omega) (by omega)
  intro k l hk hl
  apply shift_symmetry (H:=fun i j => rawTest D W i j k l) _ hp hq
  intro i hi j hj
  rw [← sub_eq_zero,CharTwo.sub_eq_add,← zero i j k l (by omega) (by omega) hk hl]
  rw [rawTest,rawTest,← map_add]
  congr 1; funext u s v y; simp only [Pi.add_apply,pow_succ]; ring

theorem col_low (trace : D.ColumnTrace (m:=4) (n:=5) adj W)
    (zero : ∀ p q k l : ℕ, p ≤ 5 → q ≤ 4 → k ≤ 1 → l ≤ 1 → colE D W p q k l = 0)
    (F : Col → K → K → K) (hF : ∀ i s y, W (D.u i) s (D.u i) y = (s+y)*F i s y)
    (i : Col) (k l : ℕ) (hk : k ≤ 2) (hl : l ≤ 2) :
    response (columnTour (a:=4) (d:=5) D adj i) D.x (F i) k l = 0 := by
  apply col_sym D adj trace F hF i k l (by omega) (by omega)
  intro p q hp hq
  apply shift_symmetry (H:=fun i j => rawTest D W p q i j) _ hk hl
  intro i hi j hj
  rw [← sub_eq_zero,CharTwo.sub_eq_add,← zero p q i j hp hq (by omega) (by omega)]
  rw [rawTest,rawTest,colE,← map_add]
  congr 1; funext u s v y; simp only [Pi.add_apply,pow_succ]; ring

theorem low_Z (r : Row) (t : Col) (adj : Adjacency D.matrix) {J : Arr K}
    (fit : Fits (D.along (root r t)) J) (gz : colStrip J 6 = 0)
    (trace : (D.along (root r t)).RowTrace (a:=4) (d:=5) adj (eval J))
    (F : Row → K → K → K) (hF : ∀ a x y, eval J x (D.x a) y (D.x a) = (x+y)*F a x y)
    (a : Row) (p q : ℕ) (hp : p ≤ 3) (hq : q ≤ 3) :
    response (D.tournaments adj a) D.u (F a) p q = 0 :=
  row_low (D.along (root r t)) adj trace
    (fun _ _ _ _ h1 h2 h3 h4 => row_shift D r t fit gz _ _ _ _ h1 h2 h3 (by omega))
    F hF a p q hp hq

theorem low_W (r : Row) (t : Col) (adj : Adjacency D.matrix) {J : Arr K}
    (fit : Fits (D.along (root r t)) J)
    (trace : (D.along (root r t)).ColumnTrace (m:=4) (n:=5) adj (eval J))
    (F : Col → K → K → K) (hF : ∀ i s y, eval J (D.u i) s (D.u i) y = (s+y)*F i s y)
    (i : Col) (p q : ℕ) (hp : p ≤ 2) (hq : q ≤ 2) :
    response (columnTour (a:=4) (d:=5) D adj i) D.x (F i) p q = 0 :=
  col_low (D.along (root r t)) adj trace
    (fun _ _ _ _ h1 h2 h3 h4 => col_shift D r t fit _ _ _ _ h1 (by omega) h3 h4)
    F hF i p q hp hq

#print axioms low_Z_diag
#print axioms low_W_diag
#print axioms low_Z
#print axioms low_W
end
end Harborth.EvenStage.Ten
