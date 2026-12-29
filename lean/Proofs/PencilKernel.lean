import PencilLocal
namespace Harborth.BasePaper.Pencil
open Harborth.Upper
open scoped Classical
noncomputable section
variable {K : Type} [Field K] {l m n a b c A B C : ℕ}
    (L : Nodes K l m n) (D : TripArc.Stars l m n)

def LocalZero (v : V l m n) {q} (z : Tensor K q) :=
  ∀ e, incident v e → value z (arg L v e) (arg L v e) = 0

/-- The diagonal-zero implication in the local star lemma. -/
def LocalSym (c C p q : ℕ) (v : V l m n) : Prop :=
  ∀ z : Tensor K q, (∀ f, starBilin L D c C p q v z f = 0) →
    LocalZero L v z → z.transpose = z

/-- The odd-degree star lemma with p = q + 1. -/
def LocalOdd (c C q : ℕ) (v : V l m n) : Prop :=
  ∀ z : Tensor K q, (∀ f, starBilin L D c C (q+1) q v z f = 0) → LocalZero L v z

lemma local_zero [CharP K 2] (v : V l m n) (z : Tensor K (h A B C))
    (hz : weighted (Xmat L A B C) (weight L) z = 0) :
    LocalZero L v (push (restrict L A B C v) z) := by
  intro e he
  obtain ⟨i,rfl⟩ := (edgeIdx l m n).surjective e
  have hz' := congrFun hz i
  rw [diag_eval,restrict_pair L v z he he,Pi.zero_apply] at hz'
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hz').resolve_left (μ_ne L _))).resolve_left
    (mul_ne_zero (rho_ne L _ _ _) (rho_ne L _ _ _))

variable [CharP K 2]

theorem star_kernel
    (hs : ∀ v, LocalSym L D c C (cap a b c v) (cap A B C v) v) :
    StarKernel L D a b c A B C := by
  intro z hy hz e d h
  obtain ⟨he,hd⟩ := shares h
  let v := common e d
  have sym := hs v _ (star_test L D v z hy) (local_zero L v z hz)
  have eq := pair_swap (push (restrict L A B C v) z) (powers _ (arg L v e)) (powers _ (arg L v d))
  rw [sym] at eq
  rw [atPair,pair_J,restrict_pair L v z he hd,restrict_pair L v z hd he,
    mul_comm (rho L C v d) (rho L C v e)]
  unfold value
  rw [eq,CharTwo.add_self_eq_zero]

theorem odd_edge (v : V l m n) (hv : cap a b c v = cap A B C v + 1)
    (ho : LocalOdd L D c C (cap A B C v) v) (z : Tensor K (h A B C))
    (hy : Ymap L D a b c A B C z = 0) (e) (he : incident v e) :
    pairing z (row L A B C e) (row L A B C e) = 0 := by
  have test := star_test L D v z hy
  rw [hv] at test
  rw [restrict_pair L v z he he,ho _ test e he,mul_zero]

theorem two_zero
    (ho : ∀ v, cap a b (c+1) v = cap a b c v + 1 → LocalOdd L D (c+1) c (cap a b c v) v)
    (z : Tensor K (h a b c)) (hy : Ymap L D a b (c+1) a b c z = 0) :
    weighted (Xmat L a b c) (weight L) z = 0 := by
  funext i
  rw [diag_eval,Pi.zero_apply]
  suffices ∀ e, pairing z (row L a b c e) (row L a b c e) = 0 by rw [this,mul_zero]
  rintro (⟨i,j⟩ | (⟨j,k⟩ | ⟨k,i⟩))
  · exact odd_edge L D (a:=a) (b:=b) (c:=c+1) (.inl i) rfl (ho _ rfl) z hy _ (.inl rfl)
  · exact odd_edge L D (a:=a) (b:=b) (c:=c+1) (.inr (.inl j)) rfl (ho _ rfl) z hy _ (.inl rfl)
  · exact odd_edge L D (a:=a) (b:=b) (c:=c+1) (.inl i) rfl (ho _ rfl) z hy _ (.inr rfl)

#print axioms star_kernel
#print axioms two_zero
end
end Harborth.BasePaper.Pencil
