import EvenStageEight

/-! Card 202, Lemma 5(c). Division by u+v at the level of the
triangular coefficient arrays. The total bound and both separate
bounds each drop by one. -/
namespace Harborth.EvenStage.Tri
open Harborth.Paper1 Harborth.Paper2
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {n b : ℕ}

def Width (b : ℕ) (f : Tri K n) := ∀ i j, f i j ≠ 0 → i.val < b ∧ j.val < b
def Quot (n b : ℕ) (F : K → K → K) : Prop :=
  ∃ f : Tri K n, Sym f ∧ Bound f ∧ Width b f ∧ ∀ x y, F x y = (x+y)*value f x y

omit [CharP K 2] in
lemma quot_zero : Quot n b (fun _ _ : K => 0) :=
  ⟨0,fun _ _ => rfl,by simp [Bound],by simp [Width],by simp [value]⟩

omit [CharP K 2] in
lemma Quot.add {F G : K → K → K} (h : Quot n b F) (k : Quot n b G) :
    Quot n b (fun x y => F x y + G x y) := by
  obtain ⟨f,sf,bf,wf,ef⟩ := h
  obtain ⟨g,sg,bg,wg,eg⟩ := k
  refine ⟨f+g,fun i j => congrArg₂ (·+·) (sf i j) (sg i j),?_,?_,?_⟩
  · intro i j ne
    by_cases h : f i j = 0
    · exact bg i j (by simpa [h] using ne)
    exact bf i j h
  · intro i j ne
    by_cases h : f i j = 0
    · exact wg i j (by simpa [h] using ne)
    exact wf i j h
  · intro x y
    simp only [ef,eg,value,Pi.add_apply,add_mul,Finset.sum_add_distrib,mul_add]

omit [CharP K 2] in
lemma Quot.scale {F : K → K → K} (h : Quot n b F) (c : K) :
    Quot n b (fun x y => c*F x y) := by
  obtain ⟨f,sf,bf,wf,ef⟩ := h
  refine ⟨c • f,fun i j => congrArg (c * ·) (sf i j),?_,?_,?_⟩
  · exact fun i j ne => bf i j (by intro z; simp [z] at ne)
  · exact fun i j ne => wf i j (by intro z; simp [z] at ne)
  · intro x y
    simp only [ef,value,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [CharP K 2] in
lemma quot_sum {ι : Type} [Fintype ι] (F : ι → K → K → K) (h : ∀ i, Quot n b (F i)) :
    Quot n b (fun x y => ∑ i, F i x y) := by
  classical
  suffices ∀ s : Finset ι, Quot n b (fun x y => ∑ i ∈ s, F i x y) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact quot_zero
  | @insert i s ne ih => simp only [Finset.sum_insert ne]; exact (h i).add ih

def single (p q : ℕ) : Tri K n :=
  fun i j => if i.val = p ∧ j.val = q then 1 else 0

omit [CharP K 2] in
lemma single_val {p q : ℕ} (hp : p < n) (hq : q < n) (x y : K) :
    value (single (n:=n) p q) x y = x^p*y^q := by
  simp only [value,single]
  rw [Finset.sum_eq_single_of_mem ⟨p,hp⟩ (Finset.mem_univ _)]
  · rw [Finset.sum_eq_single_of_mem ⟨q,hq⟩ (Finset.mem_univ _)]
    · simp
    · exact fun j _ ne => by simp [show j.val ≠ q from fun e => ne (Fin.ext e)]
  · exact fun i _ ne => by simp [show i.val ≠ p from fun e => ne (Fin.ext e)]

omit [CharP K 2] in
lemma quot_diag {q : ℕ} (hq : q < b) (cap : q+q+3 ≤ n) :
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
lemma quot_pair {p q : ℕ} (hp : p < b) (hq : q < b) (cap : p+q+3 ≤ n) :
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

lemma quot_basis (p q : ℕ) (le : q ≤ p) (hp : p ≤ b) (cap : p+q+2 ≤ n) :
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
      convert quot_diag (K:=K) (b:=b) (n:=n) (q:=p) (by omega) (by omega) using 1
      funext x y; ring
    have h := (quot_pair (K:=K) (n:=n) (b:=b) (p:=p) (q:=q)
      (by omega) (by omega) (by omega)).add (ih (q+1) (by omega) (by omega) (by omega))
    convert h using 1
    funext x y
    ring_nf
    simp [show (2:K) = 0 from by simpa using CharP.cast_eq_zero K 2]

theorem divide {f : Tri K n} (hf : Sym f) (cap : ∀ i j, f i j ≠ 0 → i.val+j.val+2 ≤ n)
    (w : Width (b+1) f) (z : ∀ i, f i i = 0) : Quot n b (value f) := by
  let W (i j : Fin n) (x y : K) := upper f i j * (x^i.val*y^j.val+x^j.val*y^i.val)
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
  exact (quot_basis i.val j.val lo.le (by omega) (cap i j ne)).scale (upper f i j)

theorem next_quotient {a d : ℕ} {x : Fin (2*a) → K} (hx : Function.Injective x)
    {u : Fin (2*d) → K} (hu : Function.Injective u) (hd : 0 < d) (ind : Independent u)
    (T : Fin (2*a) → Tournament (Fin (2*d))) {f : Fin (2*a) → Tri K (2*d)}
    (hf : ∀ r, Sym (f r)) (hb : ∀ r, Bound (f r)) (w : ∀ r, Width (b+1) (f r))
    (diag : ∀ i < d, ∀ t < 2*a, Z T x u (fun r => value (f r)) i i t = 0) :
    ∀ r, Quot (2*d) b (value (f r)) := by
  intro r
  apply divide (hf r) _ (w r)
  · exact diagonal_coeff hu (hf r) (T r) (all_rows hx hu hd ind T hf hb diag r)
  · intro i j ne
    have := hb r i j ne
    omega

#print axioms next_quotient
end
end Harborth.EvenStage.Tri

