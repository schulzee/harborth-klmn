import ThreeOdd47Space
import ThreeOdd47Half

namespace Harborth.ThreeOdd47.Slot
open MvPolynomial
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {S : System a b} {c : Poly a b}

def nilTail (a b : ℕ) : Tail a b where
  e := 0
  r := 0
  recurs := by simp
  finite := ⟨0,by simp⟩

def addHead (T : Tail a b) (p : Poly a b) : Tail a b where
  e i := if i = 0 then T.e i + p else T.e i
  r i := if i = 0 then T.r i + p else T.r i
  recurs i := by simp only [Nat.succ_ne_zero,if_false,T.recurs i]; split <;> ring
  finite := by
    obtain ⟨n,h⟩ := T.finite
    exact ⟨n+1,fun i hi => by rw [if_neg (by omega),h i (by omega)]⟩

def correct (S : System a b) (p : Poly a b) : System a b :=
  ⟨addHead S.A p,nilTail a b⟩

theorem central_prod (hc : c ∈ central a b) {E : Poly a b}
    (he : E ∈ span a b (fun _ _ s t => s < a ∧ t < b)) :
    M G (wz * c * E) = 0 := by
  rw [mul_assoc]
  apply pre_free
  exact span_mul hc he (by intros; omega)

theorem correct_lift (hs : Lift G S) (hc : c ∈ central a b) : Lift G (correct S c) := by
  constructor
  · intro i
    simp only [correct,addHead]
    split
    next hi =>
      subst i
      refine Submodule.add_mem _ (hs.dimA 0) (span_mono ?_ hc)
      unfold shapeA; intros; omega
    exact hs.dimA i
  · intro i; exact Submodule.zero_mem _
  · intro i E h
    simp only [correct,addHead]
    split
    next hi =>
      subst i
      rw [mul_add,add_mul,map_add,hs.vanA 0 E h,zero_add]
      apply central_prod hc
      exact span_mono (by unfold testA; intros; omega) h
    exact hs.vanA i E h
  · simp [correct,nilTail]
  · simp [correct,nilTail]
  · simp [correct,nilTail]

theorem correct_central (hs : Central G S) (hc : c ∈ central a b) : Central G (correct S c) := by
  constructor
  · intro i
    simp only [correct,addHead]
    split
    next hi =>
      subst i
      exact Submodule.add_mem _ (hs.dimA 0) hc
    exact hs.dimA i
  · simp [correct,nilTail]
  · intro i E h
    simp only [correct,addHead]
    split
    next hi =>
      subst i
      rw [mul_add,add_mul,map_add,hs.vanA 0 E h,zero_add]
      exact central_prod hc (span_mono (by intros; omega) h)
    exact hs.vanA i E h

theorem correct_J (S : System a b) (p : Poly a b) :
    (correct S p).J = S.A.r 0 + rev (S.A.r 0) + (p + rev p) := by
  simp [System.J,System.r,correct,addHead,nilTail,rev]
  exact add_add_add_comm _ _ _ _

theorem nilB (hs : Central G S) (i : ℕ) : S.B.r i = 0 := by
  induction i using tail_ind S.B with
  | z _ h => exact h
  | step i h => rw [S.B.recurs i,h,hs.dimB,mul_zero,add_zero]

#print axioms correct_lift
#print axioms correct_central
#print axioms correct_J
end
end Harborth.ThreeOdd47.Slot
