import ResidueDoubleJet
namespace Harborth.ResidueDouble
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a b c r m : ℕ}

abbrev Tensor (K : Type) := (K × K) → (K × K) → K
def row (y x : K) := (x,y)
def col (x y : K) := (x,y)
def line (z x : K) := (x,x+z)

lemma twice (x y : K) : x+y+y = x := by rw [add_assoc,CharTwo.add_self_eq_zero,add_zero]

lemma tr (x y z : K) : x + y ≠ z ↔ x ≠ z + y := by
  constructor
  · intro h e; exact h (by rw [e,twice])
  · intro h e; exact h (by rw [← e,twice])

def nodes (u : Fin r → K) (v : Fin m → K) (x : K) : Fin r ⊕ Fin m → K :=
  Sum.elim u (fun j => v j + x)

omit [CharP K 2] in
lemma inj {u : Fin r → K} {v : Fin m → K} (hu : Function.Injective u)
    (hv : Function.Injective v) {x : K} (h : ∀ i j, u i ≠ v j + x) :
    Function.Injective (nodes u v x) := by
  rintro (i|i) (j|j) he
  · exact congrArg Sum.inl (hu he)
  · exact (h i j he).elim
  · exact (h j i he.symm).elim
  · exact congrArg Sum.inr (hv (add_right_cancel he))

structure Labels (K : Type) [Field K] (a b c : ℕ) where
  s : Fin (2*a+1) → K
  t : Fin (2*b+1) → K
  w : Fin (2*c) → K
  si : Function.Injective s
  ti : Function.Injective t
  wi : Function.Injective w
  sep : ∀ i j k, s i + t j ≠ w k

structure Caps (a b c : ℕ) (F : Tensor K) : Prop where
  symm : ∀ p q, F p q = F q p
  zero : ∀ p, F p p = 0
  A : ∀ p y, Deg (b+c) (fun x => F p (row y x))
  B : ∀ p x, Deg (a+c) (fun y => F p (col x y))
  C : ∀ p z, Deg (a+b) (fun x => F p (line z x))

def ZeroOn {I : Type} (F : Tensor K) (v : I → K) (l : K → K × K) :=
  ∀ i j, F (l (v i)) (l (v j)) = 0

structure Adj (D : Labels K a b c) (F : Tensor K) : Prop where
  A : ∀ i, ZeroOn F (nodes D.t D.w (D.s i)) (row (D.s i))
  B : ∀ j, ZeroOn F (nodes D.s D.w (D.t j)) (col (D.t j))
  C : ∀ k, ZeroOn F (nodes D.t D.s (D.w k)) (line (D.w k))

variable {F : Tensor K} {D : Labels K a b c}
omit [CharP K 2] in
theorem star {I : Type} [Fintype I] {v : I → K} {l : K → K × K}
    (h : Caps a b c F) (hv : Function.Injective v) (hn : r < Fintype.card I)
    (d : ∀ p, Deg r (fun t => F p (l t))) (e : ZeroOn F v l) (x y : K) :
    F (l x) (l y) = 0 := by
  refine (d _).zero hv hn (fun j => ?_) y
  rw [h.symm]
  exact (d _).zero hv hn (e j) x

lemma Labels.ia (D : Labels K a b c) (i) : Function.Injective (nodes D.t D.w (D.s i)) :=
  inj D.ti D.wi (fun j k => (tr _ _ _).mp (by rw [add_comm]; exact D.sep i j k))
lemma Labels.ib (D : Labels K a b c) (j) : Function.Injective (nodes D.s D.w (D.t j)) :=
  inj D.si D.wi (fun i k => (tr _ _ _).mp (D.sep i j k))
lemma Labels.ic (D : Labels K a b c) (k) : Function.Injective (nodes D.t D.s (D.w k)) :=
  inj D.ti D.si (fun j i => by
    intro e; apply D.sep i j k; rw [e,← add_assoc,CharTwo.add_self_eq_zero,zero_add])

theorem starA (h : Caps a b c F) (e : Adj D F) (i) (x y : K) :
    F (row (D.s i) x) (row (D.s i) y) = 0 :=
  star h (D.ia i) (r:=b+c) (by simp; omega) (fun p => h.A p _) (e.A i) x y
theorem starB (h : Caps a b c F) (e : Adj D F) (j) (x y : K) :
    F (col (D.t j) x) (col (D.t j) y) = 0 :=
  star h (D.ib j) (r:=a+c) (by simp; omega) (fun p => h.B p _) (e.B j) x y
theorem starC (h : Caps a b c F) (e : Adj D F) (k) (x y : K) :
    F (line (D.w k) x) (line (D.w k) y) = 0 :=
  star h (D.ic k) (r:=a+b) (by simp; omega) (fun p => h.C p _) (e.C k) x y
end
end Harborth.ResidueDouble
