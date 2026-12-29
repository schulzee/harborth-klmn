import TwoEven47Equal
namespace Harborth.TwoEven47
open Even47 Finset Polynomial Harborth.EvenStage.Positive.Filtration TraceSystem
noncomputable section
variable {a d n t j : ℕ} (B : Table a d n) (b : Fin n) (y : Fin n → K a d)

theorem labels_weight (r : A (a+d)) :
    weight (labels (a:=a) (d:=d)) r = weight lam (index a d r) := by
  unfold weight
  apply prod_equiv (index a d)
  · intro i
    simp
  · intros; rfl

theorem diff_eval {f : PolyBox a d j}
    (hf : f ∈ Harborth.EvenStage.Positive.Filtration.box (K a d) _ t)
    (aux : Right (a+d) n t → A a → A d → K a d)
    (r : A (a+d)) (i : Right (a+d) n t) :
    diff (block B) labels y b r (ev (nodes r) (lift t f aux)) i =
      (extend s u (aux i)).eval (nodes r) + backs B b y f i (nodes r) (index a d r) := by
  rw [diff,add_comm]
  congr 1
  simp only [TraceSystem.coeff,sum_mul,ev_apply,lift,Sum.elim_inl]
  rw [sum_comm]
  unfold backs xi
  refine sum_congr rfl fun c _ => ?_
  rw [sum_comm,← (index a d).sum_comp]
  refine sum_congr rfl fun p _ => ?_
  rw [← front_at y hf,mul_sum,labels_weight]
  refine sum_congr rfl fun h _ => ?_
  simp only [block,merged,edge,labels,entry]
  ring

theorem front_zeros (hy : Function.Injective y) (ht : t ≤ n)
    {f : PolyBox a d j} (hf : f ∈ Harborth.EvenStage.Positive.Filtration.box (K a d) _ t)
    (z : K a d) (r : T a d) (h : ∀ c, face y f z c r = 0) (m : Fin t) :
    ∑ e : Fin (a+d), lam r ^ e.val * (front t f (e,m)).eval z = 0 := by
  let V (m : Fin t) := ∑ e : Fin (a+d), lam r ^ e.val * (front t f (e,m)).eval z
  have hz : V = 0 := by
    apply recover hy (by simpa using ht)
    intro c
    rw [← h c,← front_at y hf,Fintype.sum_prod_type]
    simp only [V,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  exact congrFun hz m

def LA (t : ℕ) (f : PolyBox a d j) := lift t f (auxA B b y f)
def LB (t : ℕ) (f : PolyBox a d j) := lift t f (auxB B b y f)

theorem pA (hk : 2 ≤ a+d) (hy : Function.Injective y) (ht : t ≤ n)
    {f : PolyBox a d j} (hf : f ∈ space y (localA B j) t)
    (r : A (a+d)) (p : A a) (hr : index a d r = .inl p) :
    ev (nodes r) (LA B b y t f) ∈ LinearMap.ker (P (block B) labels y b t r).mulVecLin := by
  rw [mem_P]
  constructor
  · intro m
    simp only [ev_apply,LA,lift,Sum.elim_inl,labels,nodes,hr]
    apply front_zeros y hy ht (mem_space.mp hf).1 _ _ _ m
    intro c
    rw [show xy (.inl p) = s (d:=d) p from rfl,← faceA]
    exact sum_eq_zero fun q _ => by
      rw [corner,vanA ((mem_space.mp hf).2 c).2,mul_zero]
  · intro i
    rw [LA,diff_eval B b y (mem_space.mp hf).1,nodes,hr,
      show xy (.inl p) = s (d:=d) p from rfl, backA B b y hk hy hf,CharTwo.add_self_eq_zero]

theorem pB (hk : 2 ≤ a+d) (hy : Function.Injective y) (ht : t ≤ n)
    {f : PolyBox a d j} (hf : f ∈ space y (localB B j) t)
    (r : A (a+d)) (q : A d) (hr : index a d r = .inr q) :
    ev (nodes r) (LB B b y t f) ∈ LinearMap.ker (P (block B) labels y b t r).mulVecLin := by
  rw [mem_P]
  constructor
  · intro m
    simp only [ev_apply,LB,lift,Sum.elim_inl,labels,nodes,hr]
    apply front_zeros y hy ht (mem_space.mp hf).1 _ _ _ m
    intro c
    rw [show xy (.inr q) = u (a:=a) q from rfl,← faceB]
    exact sum_eq_zero fun p _ => by
      rw [corner,vanB ((mem_space.mp hf).2 c).2,mul_zero]
  · intro i
    rw [LB,diff_eval B b y (mem_space.mp hf).1,nodes,hr,
      show xy (.inr q) = u (a:=a) q from rfl, backB B b y hk hy hf,CharTwo.add_self_eq_zero]

#print axioms pA
#print axioms pB
end
end Harborth.TwoEven47
