import ThreeOdd47SwapBase

/-! R96 §§8–9. Exchange axes. Lift exchanges the tails, Central retains the A tail. -/
namespace Harborth.ThreeOdd47.Slot
noncomputable section
variable {a b : ℕ}
namespace Swap
set_option maxHeartbeats 900000

theorem span_poly {P Q : Pred} {f : Poly a b} (hf : f ∈ span a b P)
    (h : ∀ i j s t, P i j s t → Q j i t s) : poly f ∈ span b a Q := by
  induction hf using Submodule.span_induction with
  | mem f m =>
    obtain ⟨i,j,s,t,p,rfl⟩ := m
    rw [poly_mono]
    exact mono_mem (h _ _ _ _ p)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ i j => rw [map_add];exact Submodule.add_mem _ i j
  | smul c _ _ i => rw [poly_smul];exact Submodule.smul_mem _ _ i

variable {G : B1 a b 1} {S : System a b}

theorem van_test {P Q : Pred} {f : Poly a b}
    (h : ∀ E ∈ span a b P, M G (wz * f * E) = 0)
    (hp : ∀ i j s t, Q i j s t → P j i t s) :
    ∀ E ∈ span b a Q, M (graph G) (wz * poly f * E) = 0 := by
  intro E he
  apply Transfer.span_test he
  intro i j s t q
  have e := congrArg scalar (h (mono j i t s) (mono_mem (hp _ _ _ _ q)))
  rw [← M_poly,map_mul poly,map_mul poly,poly_wz,poly_mono,map_zero] at e
  exact e

def tail (T : Tail a b) : Tail b a where
  e i := poly (T.e i)
  r i := poly (T.r i)
  recurs i := by
    have pv : poly (v : Poly a b) = v := by
      rw [v,map_mul poly,poly_X,poly_X,mul_comm];rfl
    rw [T.recurs i,map_add,map_mul poly,pv]
  finite := by
    obtain ⟨n,h⟩ := T.finite
    exact ⟨n,fun i hi => by rw [h i hi,map_zero]⟩

theorem lift (h : Lift G S) : Lift (graph G) ⟨tail S.B,tail S.A⟩ := by
  refine ⟨fun i => span_poly (h.dimB i) (fun _ _ _ _ p => p),
    fun i => span_poly (h.dimA i) (fun _ _ _ _ p => p),
    fun i => van_test (h.vanB i) (fun _ _ _ _ p => p),
    fun i => van_test (h.vanA i) (fun _ _ _ _ p => p),?_,?_⟩
  · intro i g k u v
    have e := congrArg scalar (h.mixB i g k u v)
    rw [← M_poly,map_mul poly,map_mul poly,map_mul poly,poly_wz,poly_mono,map_zero] at e
    exact e
  · intro i g k u v
    have e := congrArg scalar (h.mixA i g k u v)
    rw [← M_poly,map_mul poly,map_mul poly,map_mul poly,poly_wz,poly_mono,map_zero] at e
    exact e

theorem central (h : Central G S) : Central (graph G) ⟨tail S.A,tail S.B⟩ := by
  refine ⟨fun i => span_poly (h.dimA i) (by intros;omega),?_,
    fun i => van_test (h.vanA i) (by intros;omega)⟩
  intro i
  change poly (S.B.e i) = 0
  rw [h.dimB,map_zero]

theorem prepared (h : Prepared G S) :
    ∃ T : System b a, Prepared (graph G) T ∧ (∀ i, T.r i = poly (S.r i)) ∧ T.J = poly S.J := by
  obtain ⟨T,kind,r⟩ : ∃ T : System b a,
      (Lift (graph G) T ∨ Central (graph G) T) ∧ ∀ i, T.r i = poly (S.r i) := by
    rcases h.kind with l|c
    · refine ⟨_,Or.inl (lift l),fun i => ?_⟩
      rw [System.r,System.r,map_add,add_comm];rfl
    refine ⟨_,Or.inr (central c),fun i => ?_⟩
    rw [System.r,System.r,map_add];rfl
  have j : T.J = poly S.J := by rw [System.J,System.J,r,map_add,poly_rev]
  refine ⟨T,⟨kind,by rw [j];exact vanish G _ h.vanish,?_,?_⟩,r,j⟩
  · intro e he g hg k hk i hi
    have eq := congrArg scalar (h.startY e he g hg k hk i hi)
    rw [← col_poly,← M_poly,map_mul poly,map_mul poly,map_add,poly_mono,poly_mono,poly_mono] at eq
    rw [j,r]
    exact eq
  · intro e he g hg k hk i hi
    have eq := congrArg scalar (h.startX e he g hg k hk i hi)
    rw [← row_poly,← M_poly,map_mul poly,map_mul poly,map_add,poly_mono,poly_mono,poly_mono] at eq
    rw [j,r]
    exact eq

#print axioms prepared
end Swap

namespace Transfer
open Swap

theorem swap (h : ∀ {a b}, 2 ≤ a → 2 ≤ b → ∀ (G : B1 a b 1) (S : System a b),
    Prepared G S → eta ∣ S.J ∧ PositiveX G S) :
    ∀ {a b}, 2 ≤ a → 2 ≤ b → ∀ (G : B1 a b 1) (S : System a b),
    Prepared G S → xi ∣ S.J ∧ PositiveY G S := by
  intro a b ha hb G S p
  obtain ⟨T,q,r,j⟩ := prepared p
  obtain ⟨d,x⟩ := h hb ha (graph G) T q
  constructor
  · obtain ⟨f,hf⟩ := d
    obtain ⟨g,rfl⟩ := (poly (a:=a) (b:=b)).surjective f
    refine ⟨g,poly.injective ?_⟩
    rw [map_mul poly,poly_xi,← j,hf]
  intro i u v s t k
  apply (Swap.scalar (a:=a) (b:=b)).injective
  rw [← M_poly,map_mul poly,map_mul poly,poly_eta,poly_mono,← r,map_zero]
  exact x i v u t s k

#print axioms swap
end Transfer
end
end Harborth.ThreeOdd47.Slot

