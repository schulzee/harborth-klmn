import TwoEven47Face
namespace Harborth.TwoEven47
open Even47 Finset Polynomial Harborth.EvenStage.Positive.Filtration TraceSystem
noncomputable section
variable {a d n t j : ℕ} (B : Table a d n) (b : Fin n) (y : Fin n → K a d)

def auxA (f : PolyBox a d j) (i : Right (a+d) n t) (p : A a) (q : A d) :=
  xi B b y (.inl p) i.2.val i.1.val (corner y f p q)
def auxB (f : PolyBox a d j) (i : Right (a+d) n t) (p : A a) (q : A d) :=
  xi B b y (.inr q) i.2.val i.1.val (corner y f p q)

def lift (t : ℕ) (f : PolyBox a d j) (aux : Right (a+d) n t → A a → A d → K a d) :
    Vec (a+d) n t (K a d) := Sum.elim (front t f) (fun i => extend s u (aux i))

theorem lift_width (f : PolyBox a d j) (aux : Right (a+d) n t → A a → A d → K a d) :
    lift t f aux ∈ Harborth.EvenStage.Positive.Filtration.box (K a d) _ (a+d-1) := by
  apply mem_box.mpr
  rintro (i|i)
  · exact front_low f i
  exact extend_degree sx uy _

def backs (f : PolyBox a d j) (i : Right (a+d) n t) (z : K a d) (r : T a d) :=
  xi B b y r i.2.val i.1.val (face y f z)

theorem backA (hk : 2 ≤ a+d) (hy : Function.Injective y)
    {f : PolyBox a d j} (hf : f ∈ space y (localA B j) t)
    (i : Right (a+d) n t) (p : A a) :
    (extend s u (auxA B b y f i)).eval (s p) = backs B b y f i (s p) (.inl p) := by
  rw [atX sx u (auxA B b y f i) (fun q _ hl => liftA B b hk hy hf q i.2.isLt i.1.isLt (by omega))]
  unfold auxA backs
  rw [xi_sum B b y (fun q => (basis u q).eval (s p)) (.inl p) i.2.val i.1.val
    (fun q => corner y f p (fstHalf q))]
  simp_rw [faceA]

theorem backB (hk : 2 ≤ a+d) (hy : Function.Injective y)
    {f : PolyBox a d j} (hf : f ∈ space y (localB B j) t)
    (i : Right (a+d) n t) (q : A d) :
    (extend s u (auxB B b y f i)).eval (u q) = backs B b y f i (u q) (.inr q) := by
  rw [atY s uy (auxB B b y f i) (fun p _ hl => liftB B b hk hy hf p i.2.isLt i.1.isLt (by omega))]
  unfold auxB backs
  rw [xi_sum B b y (fun p => (basis s p).eval (u q)) (.inr q) i.2.val i.1.val
    (fun p => corner y f (fstHalf p) q)]
  simp_rw [faceB]

def base (i : Right (a+d) n t) : Right (a+d) n t := (⟨0,by have := i.1.isLt;omega⟩,i.2)

theorem backQ_B (hy : Function.Injective y)
    {f : PolyBox a d j} (hf : f ∈ space y (localA B j) t)
    (i : Right (a+d) n t) (q : A d) :
    (extend s u (auxA B b y f i)).eval (u q) + backs B b y f i (u q) (.inr q) =
      lam (.inr q)^i.1.val * ((extend s u (auxA B b y f (base i))).eval (u q) +
        backs B b y f (base i) (u q) (.inr q)) := by
  have e (h : Right (a+d) n t) :
      (extend s u (auxA B b y f h)).eval (u q) + backs B b y f h (u q) (.inr q) =
        ∑ p, (basis s p).eval (u q) * gap B b y f (fstHalf p) q h.2.val h.1.val := by
    rw [atY s uy (auxA B b y f h) (fun p _ hi => xi_row B b y f p (.inl p) h.2.val h.1.val (by omega))]
    simp only [gap,mul_add,sum_add_distrib]
    rw [xi_sum B b y (fun p => (basis s p).eval (u q)) (.inr q) h.2.val h.1.val
      (fun p => corner y f (fstHalf p) q)]
    simp_rw [faceB]
    rfl
  rw [e,e,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [gapA B b hy hf (fstHalf p) q i.2.isLt i.1.isLt,mul_left_comm]
  rfl

theorem backQ_A (hy : Function.Injective y)
    {f : PolyBox a d j} (hf : f ∈ space y (localB B j) t)
    (i : Right (a+d) n t) (p : A a) :
    (extend s u (auxB B b y f i)).eval (s p) + backs B b y f i (s p) (.inl p) =
      lam (.inl p)^i.1.val * ((extend s u (auxB B b y f (base i))).eval (s p) +
        backs B b y f (base i) (s p) (.inl p)) := by
  have e (h : Right (a+d) n t) :
      (extend s u (auxB B b y f h)).eval (s p) + backs B b y f h (s p) (.inl p) =
        ∑ q, (basis u q).eval (s p) * gap B b y f p (fstHalf q) h.2.val h.1.val := by
    rw [atX sx u (auxB B b y f h) (fun q _ hi => xi_col B b y f q (.inr q) h.2.val h.1.val (by omega))]
    simp only [gap,mul_add,sum_add_distrib]
    rw [xi_sum B b y (fun q => (basis u q).eval (s p)) (.inl p) h.2.val h.1.val
      (fun q => corner y f p (fstHalf q)),add_comm]
    simp_rw [faceA]
    rfl
  rw [e,e,mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [gapB B b hy hf p (fstHalf q) i.2.isLt i.1.isLt,mul_left_comm]
  rfl

#print axioms backA
#print axioms backB
#print axioms backQ_A
#print axioms backQ_B
end
end Harborth.TwoEven47
