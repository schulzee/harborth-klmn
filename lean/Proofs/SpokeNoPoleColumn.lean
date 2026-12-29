import SpokeNoPolePair
import SpokeNoPoleSample

namespace Harborth.BasePaper.Spoke.NoPole
open Harborth.ParallelSmallOdd Harborth.Paper1 Harborth.Upper Harborth.BasePaper.Pencil Finset
noncomputable section
variable {K : Type} [Field K] {l d n a b : ℕ} (s : Fin l → K)
    (P : TripArc.Stars l (2*d) n) (u : Fin (2*d) → K)

/-- The horizontal contribution surviving the substitution at infinity. -/
def Survives (V : Tensor K a d) (k : Fin (2*d)) : Prop :=
  ∀ p q : Fin a, (∑ j, (lagrangeWeight u j * u j ^ (d-1)) *
    ∑ i, ∑ v, (den s i)⁻¹ * (den s v)⁻¹ *
      ev _ (s i) (s v) (top V (u j)) * s i ^ p.val * s v ^ q.val *
        P.matrix K (.inl (i,k)) (.inl (v,j))) = 0

def Zeros (V : Tensor K a d) : Prop :=
  ∀ i j r t, Meets P (.inl (r,i)) (.inl (t,j)) →
    ev _ (s r) (s t) (sample V (u i) (u j)) = 0

def diag (b : ℕ) : Submodule K (Box K (b+1)) where
  carrier := {f | ∀ i, ev _ (s i) (s i) f = 0}
  zero_mem' := fun _ => map_zero _
  add_mem' := fun {x y} a b i => by rw [map_add,a i,b i,add_zero]
  smul_mem' := fun c x a i => by rw [map_smul,a i,smul_zero]

variable [CharP K 2]
lemma separate (hs : Function.Injective s) (size : l = 2*b+3) (k i : Fin (2*d))
    (f : Box K (b+1)) (z : f ∈ diag s b)
    (eq : test s P b i k f = test s P b k i f + test s P b k k f) : f = 0 := by
  have h := balance s P hs size i i k f
  rw [← eq,add_assoc] at h
  have t : ∀ x : Box K b, x+x = 0 := by intro x; funext a c; exact CharTwo.add_self_eq_zero _
  rw [t,add_zero] at h
  obtain ⟨o,e⟩ := order (K:=K) P i size
  refine detect_order hs f (fun i => z i)
    (fun r t => P.matrix K (.inl (r,i)) (.inl (t,i))) o e ?_
  intro p q
  rw [← test_apply,h]
  rfl

lemma compat (hs : Function.Injective s) (size : l = 2*b+3) (k i j : Fin (2*d))
    (V : Tensor K (b+1) d) (zero : Zeros s P u V) :
    let f := sample V (u i) (u j)
    test s P b i k f = test s P b k j f + test s P b k k f := by
  let f := sample V (u i) (u j)
  have h := balance s P hs size i j k f
  have t : test s P b i j f = 0 := by
    funext p q
    rw [test_apply]
    refine sum_eq_zero fun r _ => sum_eq_zero fun t _ => ?_
    by_cases c : Meets P (.inl (r,i)) (.inl (t,j))
    · simp [f,zero i j r t c]
    · unfold Meets at c
      push Not at c
      rw [P.matrix_free c.1,c.2,Nat.cast_zero,mul_zero]
  rw [t,zero_add] at h
  funext p q
  have e := congrFun (congrFun h p) q
  simp only [Pi.add_apply,Pi.zero_apply] at e
  exact sub_eq_zero.mp ((CharTwo.sub_eq_add _ _).trans e)

theorem column_zero_aux (hs : Function.Injective s) (size : l = 2*b+3)
    (hu : Function.Injective u) (hd : 0 < d) (k : Fin (2*d)) (V : Tensor K (b+1) d)
    (corner : V (Fin.last d) (Fin.last d) = 0) (zero : Zeros s P u V)
    (survives : Survives s P u V k) : V = 0 := by
  apply sample_inj hu hd
  apply even_joint hu (diag s b) (fun i => test s P b i k) (test s P b k)
    (test s P b k k) (separate s P hs size k) _ _ (fun i j => compat s P u hs size k i j V zero)
    (sample_total hu V corner)
  · intro i r hr
    simp_rw [sample_flip V]
    rw [extract hu _ _ (by omega),if_neg (by omega)]
  · intro j r hr
    rw [extract hu _ _ (by omega),if_neg (by omega)]
  · simp_rw [extract hu V _ (by omega : d-1 < d),if_pos (show d-1+1=d by omega)]
    funext p q
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,wt,test_apply,Pi.zero_apply]
      using survives p q
  · intro i j
    exact fun v => zero i j v v (.inl (fun sep => sep.1 rfl))

theorem column_zero (hs : Function.Injective s) (size : l = 2*a+1) (ha : 0 < a)
    (hu : Function.Injective u) (hd : 0 < d) (k : Fin (2*d)) (V : Tensor K a d)
    (corner : V (Fin.last d) (Fin.last d) = 0) (zero : Zeros s P u V)
    (survives : Survives s P u V k) : V = 0 := by
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  exact column_zero_aux s P u hs (by omega) hu hd k V corner zero survives

#print axioms column_zero
end
end Harborth.BasePaper.Spoke.NoPole
