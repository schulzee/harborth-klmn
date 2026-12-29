import ThreeOdd47Equal
namespace Harborth.ThreeOdd47.Mixed
open Harborth.TwoEven47.TraceSystem
open Harborth.Even47 (A weight)
open Harborth.TwoEven47 (recover)
open Finset Polynomial Harborth.EvenStage.Positive.Filtration
noncomputable section
variable {a d n t j l m : ℕ} (B : B1 a d n) (b : Fin n) (w : Fin n → K a d)

theorem labels_weight (r : A (a+d+1)) :
    weight (labels (a:=a) (d:=d)) r = weight lam (ix a d r) := by
  unfold weight
  apply prod_equiv (ix a d)
  · intro i
    simp
  · intros; rfl

theorem diff_eval (o : Bool) {f : PolyBox l m a d}
    (hf : f ∈ Harborth.EvenStage.Positive.Filtration.box (K a d) _ t)
    (aux : Right (a+d+1) n t → O a → O d → K a d)
    (r : A (a+d+1)) (i : Right (a+d+1) n t) :
    diff (block B) labels w b r (ev (nodes r) (lift o t f aux)) i =
      (extend o x y (aux i)).eval (nodes r) + backs B b w f i (nodes r) (ix a d r) := by
  rw [diff,add_comm]
  congr 1
  simp only [Harborth.TwoEven47.TraceSystem.coeff,sum_mul,ev_apply,lift,Sum.elim_inl]
  rw [sum_comm]
  unfold backs xi
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm,← (ix a d).sum_comp]
  refine sum_congr rfl fun p _ => ?_
  rw [← front_at w hf,mul_sum,labels_weight]
  refine sum_congr rfl fun h _ => ?_
  simp only [block,cut,edge,labels,entry]
  ring

theorem front_zeros (hy : Function.Injective w) (ht : t ≤ n)
    {f : PolyBox l m a d} (hf : f ∈ Harborth.EvenStage.Positive.Filtration.box (K a d) _ t)
    (z : K a d) (r : T a d) (h : ∀ c, face w f z c r = 0) (m : Fin t) :
    ∑ e : Fin (a+d+1), lam r ^ e.val * (front t f (e,m)).eval z = 0 := by
  let V (m : Fin t) := ∑ e : Fin (a+d+1), lam r ^ e.val * (front t f (e,m)).eval z
  have hz : V = 0 := by
    apply recover hy (by simpa using ht)
    intro c
    rw [← h c,← front_at w hf,Fintype.sum_prod_type]
    simp only [V,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  exact congrFun hz m

def LA (t : ℕ) (f : PolyBox l m a d) := lift true t f (auxA B b w f)
def LB (t : ℕ) (f : PolyBox l m a d) := lift false t f (auxB B b w f)

theorem pA (hj : j ≤ min a d) (ha : 0 < a) (hd : 0 < d) (hk : 3 ≤ a+d+1) (hy : Function.Injective w) (ht : t ≤ n)
    {f : PolyBox (a+1-j) (d-j) a d} (hf : f ∈ space w (localA (RingHom.id _) B j) t)
    (r : A (a+d+1)) (p : O a) (hr : ix a d r = .inl p) :
    ev (nodes r) (LA B b w t f) ∈ LinearMap.ker (P (block B) labels w b t r).mulVecLin := by
  rw [mem_P]
  constructor
  · intro m
    simp only [ev_apply,LA,lift,Sum.elim_inl,labels,nodes,hr]
    apply front_zeros w hy ht (mem_space.mp hf).1 _ _ _ m
    intro c
    rw [show xy (.inl p) = x (h:=d) p from rfl,← faceA false (by simp [side]) w f]
    exact sum_eq_zero fun q _ => by
      rw [corner,vanA _ ((mem_space.mp hf).2 c).2,mul_zero]
  · intro i
    rw [LA,diff_eval B b w true (mem_space.mp hf).1,nodes,hr,
      show xy (.inl p) = x (h:=d) p from rfl, backA B b w hj hd hk hy hf,CharTwo.add_self_eq_zero]

theorem pB (hj : j ≤ min a d) (ha : 0 < a) (hd : 0 < d) (hk : 3 ≤ a+d+1) (hy : Function.Injective w) (ht : t ≤ n)
    {f : PolyBox (a-j) (d+1-j) a d} (hf : f ∈ space w (localB (RingHom.id _) B j) t)
    (r : A (a+d+1)) (q : O d) (hr : ix a d r = .inr q) :
    ev (nodes r) (LB B b w t f) ∈ LinearMap.ker (P (block B) labels w b t r).mulVecLin := by
  rw [mem_P]
  constructor
  · intro m
    simp only [ev_apply,LB,lift,Sum.elim_inl,labels,nodes,hr]
    apply front_zeros w hy ht (mem_space.mp hf).1 _ _ _ m
    intro c
    rw [show xy (.inr q) = y (a:=a) q from rfl,← faceB false (by simp [side]) w f]
    exact sum_eq_zero fun p _ => by
      rw [corner,vanB _ ((mem_space.mp hf).2 c).2,mul_zero]
  · intro i
    rw [LB,diff_eval B b w false (mem_space.mp hf).1,nodes,hr,
      show xy (.inr q) = y (a:=a) q from rfl, backB B b w hj ha hk hy hf,CharTwo.add_self_eq_zero]

#print axioms pA
#print axioms pB
end
end Harborth.ThreeOdd47.Mixed

