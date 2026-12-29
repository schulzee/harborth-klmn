import SplitAllLocal
namespace Harborth.EvenStage.BundleAll.Vertical
open Harborth.BasePaper.Spoke OrderOne.Shift Finset
open OrderOne (diagTest)
noncomputable section
variable {K : Type} [Field K] {a d m n i : ℕ} {J B : Array4 K m n}
variable (D : Data K (2*a+1) (2*d)) (r : Fin (2*a+1)) (t : Fin (2*d))
set_option maxHeartbeats 1600000

lemma exchange_diag (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    (c : Cap a d (i+1) B) {p k l : ℕ} (hp : p < d) (hk : k ≤ a) (hl : l ≤ a) :
    D.defect (root r t) (diagTest (value B) p k l) = 0 := by
  let M (f g e h : ℕ) : Func K :=
    mono (f+p+1) (e+k) (g+p) (h+l) + mono (f+p) (e+k) (g+p+1) (h+l)
  have eq : diagTest (value B) p k l =
      ∑ f, ∑ g, ∑ e, ∑ h, B f g e h • M f.val g.val e.val h.val := by
    funext u s v y
    simp only [diagTest,value,OrderOne.Shift.val,mul_sum,sum_mul,Finset.sum_apply,
      Pi.smul_apply,Pi.add_apply,smul_eq_mul,M,mono,pow_add,pow_one]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => by ring
  rw [eq]
  simp only [map_sum]
  refine sum_eq_zero fun f _ => sum_eq_zero fun g _ => sum_eq_zero fun e _ =>
    sum_eq_zero fun h _ => ?_
  by_cases z : B f g e h = 0
  · simp [z]
  have cp := c f g e h z

  unfold M
  rw [map_smul,map_add,
    D.defect_mono ho adj (path_root r t) (by omega) (by omega) (by omega) (by omega),
    D.defect_mono ho adj (path_root r t) (by omega) (by omega) (by omega) (by omega),
    zero_add,smul_zero]

lemma flip_diag (sy : Extract.Symm B) (p k l : ℕ) :
    flip (diagTest (value B) p k l) = diagTest (value B) p l k := by
  funext u s v y
  have sw : value B v y u s = value B u s v y := by
    unfold value OrderOne.Shift.val
    rw [sum_comm]
    refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [sy]; ring
  simp only [flip,LinearMap.coe_mk,AddHom.coe_mk,diagTest,sw]
  ring

lemma equal_tests [CharP K 2] (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    (c : Cap a d (i+1) B) (sy : Extract.Symm B) (dv : Div J B) (sq : Square (D.along (root r t)) J)
    (p k l : ℕ) (hp : p < d) (hk : k ≤ a) (hl : l ≤ a) (eq : k=l ∨ k=l+1) :
    D.quad D.matrix (diagTest (value B) p k l) = 0 := by
  have z := exchange_diag D r t ho adj c hp hk hl
  simp only [Data.defect,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.comp_apply,
    flip_diag sy,sub_eq_zero] at z
  rw [z]
  rcases eq with rfl | rfl
  · exact CharTwo.add_self_eq_zero _
  rw [← map_add]
  refine Eq.trans ?_ (sq p l l hp hl hl)
  unfold E
  change D.quad (lift D.matrix (root r t)) _ = D.quad (lift D.matrix (root r t)) _
  congr 1
  funext u s v y
  simp only [diagTest,Pi.add_apply,dv u s v y,pow_succ]
  ring

lemma cyclic (c : Cap a d i J) {p k : ℕ} (q l : ℕ) (hp : p+2 ≤ d) (hk : k = 0) :
    E (D.along (root r t)) J p q k l = 0 := by
  let M (f g e h : ℕ) : Func K :=
    mono (f+p+1) (e+k) (g+q) (h+l) + mono (f+p) (e+k) (g+q+1) (h+l)
  have eq : (fun u s v y => (u+v)*value J u s v y*u^p*v^q*s^k*y^l) =
      ∑ f, ∑ g, ∑ e, ∑ h, J f g e h • M f.val g.val e.val h.val := by
    funext u s v y
    simp only [value,OrderOne.Shift.val,mul_sum,sum_mul,Finset.sum_apply,
      Pi.smul_apply,Pi.add_apply,smul_eq_mul,M,mono,pow_add,pow_one]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => by ring
  change D.quad (lift D.matrix (root r t))
    (fun u s v y => (u+v)*value J u s v y*u^p*v^q*s^k*y^l) = 0
  rw [eq]
  simp only [map_sum]
  refine sum_eq_zero fun f _ => sum_eq_zero fun g _ => sum_eq_zero fun e _ =>
    sum_eq_zero fun h _ => ?_
  by_cases z : J f g e h = 0
  · simp [z]
  have cp := c f g e h z

  unfold M
  rw [map_smul,map_add,D.quad_mono,D.quad_mono,Data.prodTest,Data.prodTest,
    lift_left (path_root r t) _ _ (mon_cyclic D.hx D.hu (by omega) (by omega)),
    lift_left (path_root r t) _ _ (mon_cyclic D.hx D.hu (by omega) (by omega)),zero_add,smul_zero]

lemma shift (dv : Div J B) (p q k l : ℕ) :
    E D J p q k l = E D B p q (k+1) l + E D B p q k (l+1) := by
  simp only [E,← map_add]
  congr 1
  funext u s v y
  unfold Div at dv
  simp only [dv,Pi.add_apply,pow_succ]
  ring


lemma inherit_small (c : Cap a d (i+1) B) (dv : Div J B)
    (lo : Small (D.along (root r t)) J) : Small (D.along (root r t)) B := by
  intro p q k l hp hq hk hl
  induction k generalizing l with
  | zero => exact cyclic D r t c q l hp rfl
  | succ k ih =>
    have e := lo p q k l hp hq (by omega) (by omega)
    rw [shift _ dv,ih (l+1) (by omega) (by omega),add_zero] at e
    exact e

variable [CharP K 2]
lemma close (adj : Adjacency D.matrix)
    (tr : D.RowTrace (a:=a) adj (value J)) (z : Common D J) : Square D J := by
  intro p k l hp hk hl
  have e := tr (fun _ _ _ => 0) (by intros; rw [z _ _ _,mul_zero]) (p+1) p k l hp hp hk hl
  simp only [Z,response,mul_zero,zero_mul,sum_const_zero] at e
  refine Eq.trans ?_ e.symm
  unfold E
  congr 1
  funext u s v y
  rw [pow_succ,pow_succ]
  ring

theorem diagonal [Infinite K]
    (hd : 3 ≤ d) (ho : orthogonal D.matrix) (adj : Adjacency D.matrix)
    (ind : D.JointIndependent)
    (c : Cap a d (i+1) B) (sy : Extract.Symm B) (cr : PoleCoefficients.ZeroCross D (value B))
    (dv : Div J B) (sq : Square (D.along (root r t)) J) : ∀ p k, B p p k k = 0 := by
  have diag := OddTwo.Late.local_diag D adj ind hd (value B) (fun j => by
      obtain ⟨Q,s,w,e⟩ := row_poly c sy (D.x j)
      exact ⟨Q,s,Seven.width_bound w,e⟩)
    (equal_tests D r t ho adj c sy dv sq) (by
      intro j k p q jk pq
      unfold Data.matrix
      split
      · next bit => rw [cr j p k q jk pq bit,mul_zero]
      exact zero_mul _)
  exact zero_coeff sy fun u s =>
    (row_degree c u).zero D.hx (by simp) (fun p => diag p u) s

#print axioms diagonal
#print axioms inherit_small
end
end Harborth.EvenStage.BundleAll.Vertical
