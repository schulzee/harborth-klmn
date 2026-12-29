import EvenStageLow

/-! Card 202, §4. Only the strip p=d-1 survives in equation (8).
Use Vandermonde on each lower coefficient before taking the top strip. -/
namespace Harborth.EvenStage.OrderOne
open Harborth.Paper1 Harborth.Paper2 Tri
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d : ℕ}

abbrev Strip (K : Type) (a d : ℕ) := Fin (2*d) → Fin a → Fin a → K

def AtTop (x : Fin (2*a) → K) (f : Fin (2*a) → Tri K (2*d)) (A : Strip K a d) :=
  ∀ b p q, (p : Fin (2*d)).val = d-1 →
    upper (f b) p q = ∑ e, ∑ h, A q e h * x b ^ (e.val+h.val)

theorem top_square {x : Fin (2*a) → K} (hx : Function.Injective x)
    {u : Fin (2*d) → K} (hu : Function.Injective u) (hd : 2 ≤ d)
    (ind : Independent u) (T : Fin (2*a) → Tournament (Fin (2*d)))
    {f : Fin (2*a) → Tri K (2*d)} (hf : ∀ b, Sym (f b)) (hb : ∀ b, Bound (f b))
    (width : ∀ b, Width d (f b))
    (diag : ∀ i < d, ∀ t < 2*a, Z T x u (fun b => value (f b)) i i t = 0)
    (low : ∀ p q t, p+2 ≤ d → q+2 ≤ d → t < 2*a →
      Z T x u (fun b => value (f b)) p q t = 0)
    (A : Strip K a d) (top : AtTop x f A) :
    S T x u f = ∑ q, ∑ e, ∑ h, A q e h *
      Z T x u (fun b => value (f b)) (d-1) q.val (e.val+(h.val+1)) := by
  have di := all_rows hx hu (by omega) ind T hf hb diag
  have sq (b) : rowSq (T b) u (f b) = ∑ p, ∑ q, upper (f b) p q *
      response (T b) u (value (f b)) p.val q.val := by
    apply row_expansion hu (hf b) (hb b) _ (upper_eval (hf b) (diagonal_coeff hu (hf b) (T b) (di b)))
    intro i j ne
    exact hb b i j (by intro h; simp [upper,h] at ne)
  let t : Fin (2*d) := ⟨d-1,by omega⟩
  have top_only (b) : rowSq (T b) u (f b) = ∑ q, upper (f b) t q *
      response (T b) u (value (f b)) t.val q.val := by
    rw [sq,Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
    intro p _ ne
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases h : upper (f b) p q = 0
    · rw [h,zero_mul]
    have lt : q < p := by by_contra e; simp [upper,e] at h
    have w := (width b p q (by simpa [upper,lt] using h)).1
    have neq : p.val ≠ d-1 := fun e => ne (Fin.ext e)
    have z := separate_rows T x hx u (fun b => value (f b)) p.val q.val
      (fun k hk l hl => low _ _ _ (by omega) (by omega) (by omega)) b
    rw [z,mul_zero]
  simp only [S,top_only,top _ t _ rfl,Z,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun b _ =>
    by dsimp [t]; simp only [pow_add,pow_one]; ring

#print axioms top_square
end
end Harborth.EvenStage.OrderOne

