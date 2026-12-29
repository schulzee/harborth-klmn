import KTwoPair

namespace Harborth.Two.Support
open Finset
noncomputable section
variable {K : Type} [Field K] {m n c : ℕ} {L : Labels K m n} {D : Crossings m n c}
  {ord : Fin m → Row m} {perm : Fin m → Equiv.Perm (Row n)}
  {A R : Matrix2 K m n}

def Phantom (L : Labels K m n) (e : Cell m n) : Prop :=
  (e.1 = L.a ∨ e.1 = L.b) ∧ (e.2 = L.s ∨ e.2 = L.t)

def Mixed (L : Labels K m n) (e f : Cell m n) : Prop :=
  (e.1 = L.a ∧ f.2 = L.s) ∨ (f.1 = L.a ∧ e.2 = L.s) ∨
  (e.1 = L.b ∧ f.2 = L.t) ∨ (f.1 = L.b ∧ e.2 = L.t)

def Free (L : Labels K m n) (e f : Cell m n) : Prop :=
  e.1 ≠ f.1 ∧ e.2 ≠ f.2 ∧ ¬ Phantom L e ∧ ¬ Phantom L f ∧ ¬ Mixed L e f

def hits (K : Type) [Field K] (D : Crossings m n c) (e f : Cell m n) : K :=
  ∑ i, ((if e = D.e i ∧ f = D.f i then 1 else 0) +
         (if e = D.f i ∧ f = D.e i then 1 else 0))

def localBit (K : Type) [Field K] (ord : Fin m → Row m)
    (perm : Fin m → Equiv.Perm (Row n)) (e f : Cell m n) : K :=
  ∑ i, if e.1 = ord i ∧ f.1 = ord i ∧ (perm i).symm e.2 < (perm i).symm f.2 then 1 else 0

/-- The pairing is extended by zero to the four cells that do not represent edges.
    No restriction is imposed at repeated edges, same-column pairs, mixed adjacent
    pairs or at the order around a special vertex. -/
structure Data (L : Labels K m n) (D : Crossings m n c) (ord : Fin m → Row m)
    (perm : Fin m → Equiv.Perm (Row n)) (R : Matrix2 K m n) : Prop where
  valid : ∀ i, Free L (D.e i) (D.f i)
  zero : ∀ e f, Phantom L e ∨ Phantom L f → R e f = 0
  crossing : ∀ e f, Free L e f → R e f = hits K D e f
  order : ∀ i j k, j ≠ k → R (ord i,j) (ord i,k) =
    if (perm i).symm j < (perm i).symm k then 1 else 0

theorem cover (inj : Function.Injective ord) (left : ∀ i, L.a ≠ ord i)
    (right : ∀ i, L.b ≠ ord i) (x : Row m) (xa : x ≠ L.a) (xb : x ≠ L.b) :
    ∃ i, ord i = x := by
  have a : L.a ∉ univ.image ord := by simpa using fun i => (left i).symm
  have b : L.b ∉ insert L.a (univ.image ord) := by
    simp [L.ab.symm, fun i => (right i).symm]
  have h : insert L.b (insert L.a (univ.image ord)) = univ := by
    apply eq_univ_of_card
    rw [card_insert_of_notMem b, card_insert_of_notMem a, card_image_of_injective _ inj]
    simp [Row]
  have hx : x ∈ insert L.b (insert L.a (univ.image ord)) := h.symm ▸ mem_univ x
  simpa [xb, xa] using hx

theorem hits_same (D : Crossings m n c) (e f : Cell m n) (h : e.1 = f.1) :
    hits K D e f = 0 := by
  apply sum_eq_zero
  intro i _
  have no : ¬ (e = D.e i ∧ f = D.f i) := by
    rintro ⟨rfl,rfl⟩
    exact D.rows i h
  have no' : ¬ (e = D.f i ∧ f = D.e i) := by
    rintro ⟨rfl,rfl⟩
    exact D.rows i h.symm
  simp only [if_neg no, if_neg no', add_zero]

theorem hits_phantom (data : Data L D ord perm R) (e f : Cell m n)
    (h : Phantom L e ∨ Phantom L f) : hits K D e f = 0 := by
  apply sum_eq_zero
  intro i _
  have ne := (data.valid i).2.2.1
  have nf := (data.valid i).2.2.2.1
  have no : ¬ (e = D.e i ∧ f = D.f i) := by
    rintro ⟨rfl,rfl⟩
    exact h.elim ne nf
  have no' : ¬ (e = D.f i ∧ f = D.e i) := by
    rintro ⟨rfl,rfl⟩
    exact h.elim nf ne
  simp only [if_neg no, if_neg no', add_zero]

theorem mixed_zero (clean : Clean L A) {e f : Cell m n} (h : Mixed L e f) : A e f = 0 := by
  obtain ⟨i,j⟩ := e
  obtain ⟨k,l⟩ := f
  simp only [Mixed] at h
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact (clean.mix k j).1
  · exact (clean.mix i l).2.1
  · exact (clean.mix k j).2.2.1
  · exact (clean.mix i l).2.2.2

theorem pointwise (inj : Function.Injective ord) (left : ∀ i, L.a ≠ ord i)
    (right : ∀ i, L.b ≠ ord i) (data : Data L D ord perm R) (clean : Clean L A)
    (e f : Cell m n) :
    A e f * R e f = A e f * hits K D e f + A e f * localBit K ord perm e f := by
  obtain ⟨i,j⟩ := e
  obtain ⟨k,l⟩ := f
  by_cases jl : j = l
  · subst l; simp [clean.col]
  by_cases ik : i = k
  · subst k
    by_cases ia : i = L.a
    · subst i; simp [(clean.special j l).1]
    by_cases ib : i = L.b
    · subst i; simp [(clean.special j l).2]
    obtain ⟨t,rfl⟩ := cover inj left right i ia ib
    rw [hits_same D (ord t,j) (ord t,l) rfl, mul_zero, zero_add, data.order t j l jl]
    unfold localBit
    rw [sum_eq_single t]
    · simp
    · intro u _ hu
      simp [inj.eq_iff, Ne.symm hu]
    · simp
  have h : localBit K ord perm (i,j) (k,l) = 0 := by
    apply sum_eq_zero
    intro u _
    exact if_neg (fun eq => ik (eq.1.trans eq.2.1.symm))
  rw [h, mul_zero, add_zero]
  by_cases ph : Phantom L (i,j) ∨ Phantom L (k,l)
  · rw [data.zero _ _ ph, hits_phantom data _ _ ph]
  by_cases mix : Mixed L (i,j) (k,l)
  · rw [mixed_zero clean mix, zero_mul, zero_mul]
  rw [data.crossing _ _ ⟨ik, jl, fun he => ph (.inl he), fun hf => ph (.inr hf), mix⟩]

theorem exchange {ι : Type} [Fintype ι] (A : Matrix2 K m n)
    (B : ι → Matrix2 K m n) :
    (∑ e, ∑ f, A e f * ∑ i, B i e f) = ∑ i, ∑ e, ∑ f, A e f * B i e f := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm (s := univ (α := ι))]
  refine sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]

theorem hit_sum (D : Crossings m n c) (A : Matrix2 K m n) :
    (∑ e, ∑ f, A e f * hits K D e f) = ∑ i, (A (D.e i) (D.f i) + A (D.f i) (D.e i)) := by
  unfold hits
  rw [exchange A (fun i e f => (if e = D.e i ∧ f = D.f i then 1 else 0) +
         (if e = D.f i ∧ f = D.e i then 1 else 0))]
  refine sum_congr rfl fun i _ => ?_
  simp [mul_add, mul_ite, Finset.sum_add_distrib, ite_and, Finset.sum_ite_irrel]

theorem star_sum (A : Matrix2 K m n) (ord : Fin m → Row m)
    (perm : Fin m → Equiv.Perm (Row n)) :
    (∑ e, ∑ f, A e f * localBit K ord perm e f) = ∑ i, star A (ord i) (perm i) := by
  unfold localBit
  rw [exchange A (fun i e f => if e.1 = ord i ∧ f.1 = ord i ∧
       (perm i).symm e.2 < (perm i).symm f.2 then 1 else 0)]
  refine sum_congr rfl fun i _ => ?_
  simp [Fintype.sum_prod_type, mul_ite, ite_and, Finset.sum_ite_irrel, star]

theorem decompose (inj : Function.Injective ord) (left : ∀ i, L.a ≠ ord i)
    (right : ∀ i, L.b ≠ ord i) (data : Data L D ord perm R) (clean : Clean L A) :
    (∑ e, ∑ f, A e f * R e f) =
      (∑ i, (A (D.e i) (D.f i) + A (D.f i) (D.e i))) +
      (∑ i, star A (ord i) (perm i)) := by
  simp only [pointwise inj left right data clean, sum_add_distrib, hit_sum, star_sum]

#print axioms decompose
end
end Harborth.Two.Support
