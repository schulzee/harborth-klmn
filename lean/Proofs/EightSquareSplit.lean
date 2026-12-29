import EightSquareLift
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

lemma split (i : Fin 8) (hi : i ∉ T) (Q : Tri K (2*m+1)) (w : Tri.Width m Q)
    (di : ∀ x y, Tri.value (F i) x y = (x+y) * Tri.value Q x y) :
    localSq D.x (columnTour (d:=4) D adj i) Q = D.u i ^ 2 *
      Harborth.BasePaper.Spoke.Seven.probe (columnTour (d:=4) D adj i) D.x (Tri.value (F i))
        (fun x y => x^m * value (primary J) (D.u i) y) := by
  have eq : projectQ D.x (Tri.value Q) =
      D.u i ^ 2 • (fun x y : K => x^m * value (primary J) (D.u i) y) := by
    funext x y
    have e := top D J hm (D.u i) (D.u i) y
    simp only [fac,di,← mul_assoc (D.x _ + _),← sq,fit.strip_top] at e
    simp only [projectQ,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,smul_eq_mul,e]
    ring
  have z := multiplier D.hx (columnTour (d:=4) D adj i) (Tri.value (F i)) Q w
    (fun p q hp hq => vanish D J r t hlift fit adj tr F fac hm T ht ga em p q hp hq i hi)
  rw [eq,map_smul,smul_eq_mul] at z
  refine Eq.trans ?_ z
  simp only [localSq,Harborth.BasePaper.Spoke.Seven.probe,timesU,LinearMap.coe_mk,AddHom.coe_mk,di,CharTwo.sub_eq_add]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem weighted (ind : D.JointIndependent) (Q : Fin 8 → Tri K (2*m+1))
    (w : ∀ i ∉ T, Tri.Width m (Q i))
    (di : ∀ i ∉ T, ∀ x y, Tri.value (F i) x y = (x+y) * Tri.value (Q i) x y) :
    (∑ i, weight D.u T i * localSq D.x (columnTour (d:=4) D adj i) (Q i)) = 0 := by
  rw [← lift_weight D J r t hlift fit adj tr F fac hm T ht ga]
  simp only [lhs,LinearMap.coe_mk,AddHom.coe_mk]
  refine sum_congr rfl fun i _ => ?_
  have e : (fun x y : K => x^m * ((weightPoly D.u T).eval (D.u i) *
      value (primary J) (D.u i) y)) = (weightPoly D.u T).eval (D.u i) •
        (fun x y : K => x^m * value (primary J) (D.u i) y) := by
    funext x y; simp only [Pi.smul_apply,smul_eq_mul]; ring
  rw [e,map_smul,smul_eq_mul,weight]
  by_cases ht' : i ∈ T
  · simp [weightPoly_zero D.u T i ht']
  have nz : D.u i ≠ 0 := by
    obtain ⟨δ,h⟩ := joint_columns ind (fun _ => 1)
    intro z
    have b := h i
    simp [z] at b
  rw [split D J r t hlift fit adj tr F fac hm T ht ga em i ht' (Q i) (w i ht') (di i ht')]
  field_simp

end
end Harborth.EvenStage.Eight.Square

