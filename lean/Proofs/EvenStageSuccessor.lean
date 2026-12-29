import EvenStageCoeff

/-! Card 202, Lemma 5(a), arbitrary exact stages. The row factor kills
the predecessor's common restrictions. Its already proved identity
supplies the endpoint instead of a fresh key hypothesis. -/
namespace Harborth.EvenStage.OrderOne
open Harborth.Paper1 Harborth.Paper2
noncomputable section
variable {K : Type} [Field K] {a d N i : ℕ}

def restricted (T : Fin (2*a) → Tournament (Fin (2*d))) (x : Fin (2*a) → K)
    (u : Fin (2*d) → K) (W : Func K) : RowArray K (2*a) (2*d) :=
  fun b r t => tourEntry (K:=K) ((T b).adj r t) * W (u r) (x b) (u t) (x b)

def Steps (N : ℕ) (W : ℕ → Func K) :=
  ∀ i < N, ∀ u s v y, W i u s v y = (s+y) * W (i+1) u s v y

def Squares (N : ℕ) (W : ℕ → Func K) (T : Fin (2*a) → Tournament (Fin (2*d)))
    (x : Fin (2*a) → K) (u : Fin (2*d) → K) (P : Mask K a d) (V : Vertical K a d) :=
  ∀ i ≤ N, rawS x u (restricted T x u (W i)) = initialSquare x u (lifted x u P V (W i))

variable {x : Fin (2*a) → K} {u : Fin (2*d) → K}
    {T : Fin (2*a) → Tournament (Fin (2*d))} {P : Mask K a d} {V : Vertical K a d}
    {W : ℕ → Func K}

lemma gap_shift (step : Steps N W) (hi : i < N) (p q k l : ℕ) :
    gap (tests x u P V (W (i+1))) k l p q = tests x u P V (W i) p q k l := by
  simp only [gap,tests,rawF,powerWeight,lifted,step i hi,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => by ring

def InitialKeys (a d : ℕ) (F : Tests K) := ∀ c ≤ 1, ∀ r m k l,
  r+c < d → m < d+c → k+c < a → l < a+c → gap F k l (r+1) m + gap F k l r (m+1) = 0

theorem low_tests (hx : Function.Injective x) (hu : Function.Injective u)
    {A : ℕ → Strip K a d} (bounds : ∀ i ≤ N, Bounds i (A i) (W i))
    (steps : Steps N W) (keys : InitialKeys a d (tests x u P V (W 0))) :
    Low a d N (fun i => tests x u P V (W i)) := by
  constructor
  · intro j hj r m k l hr hk
    rw [E,cyclic_sum hx hu P V (bounds j hj) _ _ _ _ (by omega) hk,
      cyclic_sum hx hu P V (bounds j hj) _ _ _ _ (by omega) hk,zero_add]
  · intro c hc r m k l hr hm hk hl
    unfold E
    rw [add_add_add_comm]
    exact keys c hc r m k l hr hm hk hl
  · intro j hj r m k l
    unfold E
    rw [add_add_add_comm,← gap_shift (x:=x) (u:=u) (P:=P) (V:=V) steps hj (r+1) m k l,
      ← gap_shift (x:=x) (u:=u) (P:=P) (V:=V) steps hj r (m+1) k l]
    rfl

theorem identities [CharP K 2] (hx : Function.Injective x) (hu : Function.Injective u)
    (axes : ∀ k l p q, Axis x u k l × Axis u x p q)
    (steps : Steps N W) (squares : Squares N W T x u P V)
    (tier : tierZero a d (tests x u P V (W 0))) (i : ℕ) (hi : i ≤ N) :
    Identity a d (tests x u P V (W i)) (rawZ x u (restricted T x u (W i))) := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro p hp q hq k hk l hl hsum
    apply endpoint (a:=a) (d:=d) _ _ _ _ _ _ hp hq hk hl hsum
    · intro r hr t ht e he h hh
      obtain ⟨A,B⟩ := axes e h r t
      exact initial_derivatives A B hx hu (by omega) (by omega) (by omega) (by omega)
        _ _ (squares i hi)
    · intro e he r hr t ht
      cases i with
      | zero => exact tier.symmetric e _ r t he (by omega) hr ht
      | succ j =>
        rw [gap_shift steps hi,gap_shift steps hi]
        have h := ih j (by omega) (by omega) r hr t ht e he.le (a-1) (by omega) (by omega)
        have z : rawZ x u (restricted T x u (W j)) r t (e+(a-1)) = 0 := by
          simp [rawZ,restricted,steps j hi,char2_add_self]
        apply sub_eq_zero.mp
        rw [char2_sub_eq_add,← h,z]

#print axioms identities
#print axioms low_tests
end
end Harborth.EvenStage.OrderOne

