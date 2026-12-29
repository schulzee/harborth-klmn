import ThreeOdd47Face
namespace Harborth.ThreeOdd47.Mixed
open Harborth.TwoEven47.TraceSystem
open Finset Polynomial Harborth.EvenStage.Positive.Filtration
noncomputable section
variable {a d n t j l m : ℕ} (B : B1 a d n) (b : Fin n) (w : Fin n → K a d)

def auxA (f : PolyBox l m a d) (i : Right (a+d+1) n t) (p : O a) (q : O d) :=
  xi B b w (.inl p) i.2.val i.1.val (corner w f p q)
def auxB (f : PolyBox l m a d) (i : Right (a+d+1) n t) (p : O a) (q : O d) :=
  xi B b w (.inr q) i.2.val i.1.val (corner w f p q)

def lift (o : Bool) (t : ℕ) (f : PolyBox l m a d) (aux : Right (a+d+1) n t → O a → O d → K a d) :
    Vec (a+d+1) n t (K a d) := Sum.elim (front t f) (fun i => extend o x y (aux i))

theorem lift_width (o : Bool) (hs : l+m ≤ a+d+1) (f : PolyBox l m a d) (aux : Right (a+d+1) n t → O a → O d → K a d) :
    lift o t f aux ∈ Harborth.EvenStage.Positive.Filtration.box (K a d) _ (a+d+1-1) := by
  apply mem_box.mpr
  rintro (i|i)
  · exact front_low hs f i
  simpa [lift] using extend_degree o (xin (a:=a) (h:=d)) yin (aux i)

def backs (f : PolyBox l m a d) (i : Right (a+d+1) n t) (z : K a d) (r : T a d) :=
  xi B b w r i.2.val i.1.val (face w f z)

theorem backA (hj : j ≤ min a d) (hd : 0 < d) (hk : 3 ≤ a+d+1) (hy : Function.Injective w)
    {f : PolyBox (a+1-j) (d-j) a d} (hf : f ∈ space w (localA (RingHom.id _) B j) t)
    (i : Right (a+d+1) n t) (p : O a) :
    (extend true x y (auxA B b w f i)).eval (x p) = backs B b w f i (x p) (.inl p) := by
  rw [atX true xin y (auxA B b w f i) (fun q _ hl => liftA B b hj hd hk hy hf q i.2.isLt i.1.isLt (by simp [side] at *; omega))]
  unfold auxA backs
  rw [xi_sum B b w (fun q => (basis (!true) y q).eval (x p)) (.inl p) i.2.val i.1.val
    (fun q => corner w f p (fstHalf (!true) q))]
  simp_rw [faceA (!true) (by simp [side]) w f]

theorem backB (hj : j ≤ min a d) (ha : 0 < a) (hk : 3 ≤ a+d+1) (hy : Function.Injective w)
    {f : PolyBox (a-j) (d+1-j) a d} (hf : f ∈ space w (localB (RingHom.id _) B j) t)
    (i : Right (a+d+1) n t) (q : O d) :
    (extend false x y (auxB B b w f i)).eval (y q) = backs B b w f i (y q) (.inr q) := by
  rw [atY false x yin (auxB B b w f i) (fun p _ hl => liftB B b hj ha hk hy hf p i.2.isLt i.1.isLt (by simp [side] at *; omega))]
  unfold auxB backs
  rw [xi_sum B b w (fun p => (basis false x p).eval (y q)) (.inr q) i.2.val i.1.val
    (fun p => corner w f (fstHalf false p) q)]
  simp_rw [faceB false (by simp [side]) w f]

def base (i : Right (a+d+1) n t) : Right (a+d+1) n t := (⟨0,by have := i.1.isLt;omega⟩,i.2)

theorem backQ_B (hy : Function.Injective w)
    {f : PolyBox (a+1-j) (d-j) a d} (hf : f ∈ space w (localA (RingHom.id _) B j) t)
    (i : Right (a+d+1) n t) (q : O d) :
    (extend true x y (auxA B b w f i)).eval (y q) + backs B b w f i (y q) (.inr q) =
      lam (.inr q)^i.1.val * ((extend true x y (auxA B b w f (base i))).eval (y q) +
        backs B b w f (base i) (y q) (.inr q)) := by
  have e (h : Right (a+d+1) n t) :
      (extend true x y (auxA B b w f h)).eval (y q) + backs B b w f h (y q) (.inr q) =
        ∑ p, (basis true x p).eval (y q) * gap B b w f (fstHalf true p) q h.2.val h.1.val := by
    rw [atY true x yin (auxA B b w f h) (fun p _ hi => xi_row B b w f p (.inl p) h.2.val h.1.val (by simp [side] at *; omega))]
    simp only [gap,mul_add,sum_add_distrib]
    rw [xi_sum B b w (fun p => (basis true x p).eval (y q)) (.inr q) h.2.val h.1.val
      (fun p => corner w f (fstHalf true p) q)]
    simp_rw [faceB true (by simp [side]) w f]
    rfl
  rw [e,e,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [gapA B b hy hf (fstHalf true p) q i.2.isLt i.1.isLt,mul_left_comm]
  rfl

theorem backQ_A (hy : Function.Injective w)
    {f : PolyBox (a-j) (d+1-j) a d} (hf : f ∈ space w (localB (RingHom.id _) B j) t)
    (i : Right (a+d+1) n t) (p : O a) :
    (extend false x y (auxB B b w f i)).eval (x p) + backs B b w f i (x p) (.inl p) =
      lam (.inl p)^i.1.val * ((extend false x y (auxB B b w f (base i))).eval (x p) +
        backs B b w f (base i) (x p) (.inl p)) := by
  have e (h : Right (a+d+1) n t) :
      (extend false x y (auxB B b w f h)).eval (x p) + backs B b w f h (x p) (.inl p) =
        ∑ q, (basis true y q).eval (x p) * gap B b w f p (fstHalf true q) h.2.val h.1.val := by
    rw [atX false xin y (auxB B b w f h) (fun q _ hi => xi_col B b w f q (.inr q) h.2.val h.1.val (by simp [side] at *; omega))]
    simp only [gap,mul_add,sum_add_distrib]
    rw [xi_sum B b w (fun q => (basis true y q).eval (x p)) (.inl p) h.2.val h.1.val
      (fun q => corner w f p (fstHalf true q)),add_comm]
    simp_rw [faceA true (by simp [side]) w f]
    rfl
  rw [e,e,mul_sum]
  refine sum_congr rfl fun q _ => ?_
  rw [gapB B b hy hf p (fstHalf true q) i.2.isLt i.1.isLt,mul_left_comm]
  rfl

#print axioms backA
#print axioms backB
#print axioms backQ_A
#print axioms backQ_B
end
end Harborth.ThreeOdd47.Mixed

