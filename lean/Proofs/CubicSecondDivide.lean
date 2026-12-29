import EvenStageDivide
import SpokeAlternationFixed
import SixColumnSquare

/-! K567 §6. Tight total degree after division by u+v. The usual
triangular quotient stores a one-degree slack, which we remove here. -/
namespace Harborth.BasePaper.Spoke.Cubic
open Harborth.EvenStage Harborth.EvenStage.Tri Harborth.Paper1 Harborth.Paper2
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {n b : ℕ}

omit [CharP K 2] in
lemma tight_diag {q : ℕ} (hq : q < b) (cap : q+q+2 ≤ n) :
    Quot n b (fun x y : K => (x+y)*(x^q*y^q)) := by
  refine ⟨single q q,?_,?_,?_,fun x y => by rw [single_val (by omega) (by omega)]⟩
  · intro i j; simp [single,and_comm]
  · intro i j ne
    by_cases h : i.val=q ∧ j.val=q
    · omega
    simp [single,h] at ne
  · intro i j ne
    by_cases h : i.val=q ∧ j.val=q
    · omega
    simp [single,h] at ne

omit [CharP K 2] in
lemma tight_pair {p q : ℕ} (hp : p < b) (hq : q < b) (cap : p+q+2 ≤ n) :
    Quot n b (fun x y : K => (x+y)*(x^p*y^q+x^q*y^p)) := by
  refine ⟨single p q + single q p,?_,?_,?_,?_⟩
  · intro i j; simp [single,and_comm,add_comm]
  · intro i j ne
    by_cases h : i.val=p ∧ j.val=q
    · omega
    by_cases k : i.val=q ∧ j.val=p
    · omega
    simp [single,h,k] at ne
  · intro i j ne
    by_cases h : i.val=p ∧ j.val=q
    · omega
    by_cases k : i.val=q ∧ j.val=p
    · omega
    simp [single,h,k] at ne
  · intro x y
    dsimp only
    rw [← single_val (n:=n) (p:=p) (q:=q) (by omega) (by omega),
        ← single_val (n:=n) (p:=q) (q:=p) (by omega) (by omega)]
    simp [value,add_mul,Finset.sum_add_distrib]

lemma tight_basis (p q : ℕ) (le : q ≤ p) (hp : p ≤ b) (cap : p+q+1 ≤ n) :
    Quot n b (fun x y : K => x^p*y^q+x^q*y^p) := by
  induction p generalizing q with
  | zero =>
    have : q = 0 := by omega
    subst q; simp only [char2_add_self]; exact quot_zero
  | succ p ih =>
    by_cases e : q = p+1
    · subst q; simp only [char2_add_self]; exact quot_zero
    by_cases e : q = p
    · subst q
      convert tight_diag (K:=K) (b:=b) (n:=n) (q:=p) (by omega) (by omega) using 1
      funext x y; ring
    have h := (tight_pair (K:=K) (n:=n) (b:=b) (p:=p) (q:=q)
      (by omega) (by omega) (by omega)).add (ih (q+1) (by omega) (by omega) (by omega))
    convert h using 1
    funext x y
    ring_nf
    simp [show (2:K) = 0 from by simpa using CharP.cast_eq_zero K 2]

theorem tight_divide {f : Tri K 8} (hf : Sym f) (cap : ∀ i j, f i j ≠ 0 → i.val+j.val+1 ≤ n)
    (w : Width (b+1) f) (z : ∀ i, f i i = 0) : Quot n b (value f) := by
  let W (i j : Fin 8) (x y : K) := upper f i j * (x^i.val*y^j.val+x^j.val*y^i.val)
  have eq : value f = fun x y => ∑ i, ∑ j, W i j x y := by
    funext x y
    rw [upper_eval hf z]
    simp only [value,W,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [eq]
  apply quot_sum (F:=fun i x y => ∑ j, W i j x y)
  intro i
  apply quot_sum (W i)
  intro j
  by_cases h : upper f i j = 0
  · simp only [W,h,zero_mul]; exact quot_zero
  have lo : j < i := by by_contra e; simp [upper,e] at h
  have ne : f i j ≠ 0 := by simpa [upper,lo] using h
  have hi := (w i j ne).1
  exact (tight_basis i.val j.val lo.le (by omega) (cap i j ne)).scale (upper f i j)


theorem second {u : Fin 8 → K} {T : Tournament (Fin 8)} {Q : Tri K 8}
    (hu : Function.Injective u) (ind : SixColumn.Independent u)
    (sym : Tri.Sym Q) (cap : ∀ i j, Q i j ≠ 0 → i.val+j.val ≤ 5)
    (zero : ∀ p q : ℕ, p ≤ 3 → q ≤ 3 → EvenStage.response T u (Tri.value Q) p q = 0) :
    ∃ k : Tri K 8, Tri.Sym k ∧ (∀ i j, k i j ≠ 0 → i.val+j.val ≤ 4) ∧
      ∀ x y, Tri.value Q x y = (x-y)*Tri.value k x y := by
  have hi : Tri.Independent u := fun i => ind (fun j => if i=j then 1 else 0)
  have hb : Tri.Bound Q := by intro i j ne; have := cap i j ne;omega
  have diag := Tri.alternating (d:=4) hu (by decide) hi sym hb T
    (fun i h => zero i i (by omega) (by omega))
  obtain ⟨k,s,b,_,eq⟩ := tight_divide (n:=6) (b:=5) sym
    (by intro i j ne; have := cap i j ne;omega)
    (by intro i j ne; have := cap i j ne;omega)
    (Tri.diagonal_coeff hu sym T diag)
  refine ⟨Extract.extendTri 8 k,Extract.ext_sym s,?_,?_⟩
  · intro i j ne
    unfold Extract.extendTri at ne
    split at ne
    · have bound := b _ _ ne
      dsimp at bound; omega
    contradiction
  · intro x y
    rw [CharTwo.sub_eq_add,Extract.ext_value (show 6 ≤ 8 by decide),eq]

#print axioms second
end
end Harborth.BasePaper.Spoke.Cubic

