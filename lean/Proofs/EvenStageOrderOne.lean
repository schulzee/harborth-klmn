import EvenStageTop

/-! Card 202, §4. Reconstruct the horizontal square from the surviving
strip. The reduction below states exactly which path and coefficient
identities still need to be supplied at a successor stage. -/
namespace Harborth.EvenStage.OrderOne
open Harborth.Paper1 Harborth.Paper2 Harborth.Two Tri Polynomial
noncomputable section
variable {K : Type} [Field K] {a d r s : ℕ}

abbrev Mask (K : Type) (a d : ℕ) := Fin (2*a) → Fin (2*a) → Fin (2*d) → K

def stripValue (A : Strip K a d) (s v y : K) :=
  ∑ q, ∑ e, ∑ h, A q e h * s ^ e.val * v ^ q.val * y ^ h.val

def masked (x : Fin (2*a) → K) (u : Fin (2*d) → K) (P : Mask K a d) (A : Strip K a d) :
    Mask K a d := fun b c i => P b c i * stripValue A (x b) (u i) (x c)

def H (x : Fin (2*a) → K) (u : Fin (2*d) → K) (Y : Mask K a d) (q e h : ℕ) :=
  ∑ b, ∑ c, ∑ i, factor x c b * lagWt u i * Y b c i * x b^e * u i^q * x c^h

lemma commute {ι κ τ μ ν ρ : Type} [Fintype ι] [Fintype κ] [Fintype τ]
    [Fintype μ] [Fintype ν] [Fintype ρ] (g : ι → κ → τ → μ → ν → ρ → K) :
    (∑ i, ∑ j, ∑ k, ∑ b, ∑ c, ∑ t, g i j k b c t) =
    ∑ b, ∑ c, ∑ t, ∑ i, ∑ j, ∑ k, g i j k b c t := by
  let w (i : ι × κ × τ) (j : μ × ν × ρ) := g i.1 i.2.1 i.2.2 j.1 j.2.1 j.2.2
  simpa only [w,Fintype.sum_prod_type] using
    (Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=w))

lemma reconstruct (x : Fin (2*a) → K) (u : Fin (2*d) → K) (P : Mask K a d)
    (A : Strip K a d) (binary : ∀ b c i, P b c i ^ 2 = P b c i) :
    (∑ q, ∑ e, ∑ h, A q e h * H x u (masked x u P A) q.val e.val h.val) =
    horizontalSq x u (masked x u P A) := by
  simp only [H,Finset.mul_sum,horizontalSq]
  rw [commute]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun i _ => ?_
  have eq : masked x u P A b c i ^ 2 =
      masked x u P A b c i * stripValue A (x b) (u i) (x c) := by
    unfold masked; rw [mul_pow,binary]; ring
  rw [eq]
  simp only [stripValue,Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun e _ =>
    Finset.sum_congr rfl fun h _ => by ring

def StripTests (x : Fin (2*a) → K) (u : Fin (2*d) → K) (P : Mask K a d)
    (A : Strip K a d) (F : Tests K) :=
  ∀ q e h, A q e h ≠ 0 → q.val+2 ≤ d ∧ e.val+2 ≤ a ∧ h.val+3 ≤ a ∧
    F (d-1) q.val e.val (h.val+1) = H x u (masked x u P A) q.val e.val h.val ∧
    F q.val (d-1) e.val (h.val+1) = 0

def Stage (N : ℕ) (T : Fin (2*a) → Tournament (Fin (2*d))) (x : Fin (2*a) → K)
    (u : Fin (2*d) → K) (J : Table K r s) :=
  (∀ i j, ((J i j).eval X).natDegree < 2*a) ∧ Start 1 x d J ∧
  ∃ (F : ℕ → Tests K) (A : Strip K a d) (P : Mask K a d),
    Low a d N F ∧ (∀ b c i, P b c i ^ 2 = P b c i) ∧ StripTests x u P A (F N) ∧
    ∀ f, Layer (d:=d) 1 0 x J f → AtTop x f A ∧
      Identity a d (F N) (Z T x u (fun b => value (f b)))

theorem schedule [CharP K 2] (ha : 2 ≤ a) (hd : 2 ≤ d)
    {x : Fin (2*a) → K} (hx : Function.Injective x) {u : Fin (2*d) → K}
    (hu : Function.Injective u) (ind : Independent u)
    {N : ℕ} {T : Fin (2*a) → Tournament (Fin (2*d))} {J : Table K r s}
    (h : Stage N T x u J) : Schedule 1 T x u J := by
  obtain ⟨deg,start,F,A,P,low,bit,strip,tests⟩ := h
  refine ⟨deg,start,?_⟩
  intro j hj f layer
  have e : j = 0 := by omega
  subst j
  obtain ⟨top,idn⟩ := tests f layer
  have di (i : ℕ) (hi : i < d) (t : ℕ) (ht : t < 2*a) :
      Z T x u (fun b => value (f b)) i i t = 0 := by
    have eq := idn i hi.le i hi (min a t) (by omega) (t-a) (by omega) (by omega)
    rw [show min a t + (t-a)=t by omega,char2_add_self] at eq
    exact eq
  refine ⟨di,fun _ => ⟨masked x u P A,?_⟩⟩
  have w : ∀ b, Width d (f b) := by simpa using layer.2.2.1
  rw [top_square hx hu hd ind T layer.1 layer.2.1 w di
    (low.response_zero ha N le_rfl idn) A top,← reconstruct x u P A bit]
  refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun e _ =>
    Finset.sum_congr rfl fun h _ => ?_
  by_cases z : A q e h = 0
  · simp [z]
  obtain ⟨hq,he,hh,first,second⟩ := strip q e h z
  rw [idn _ (by omega) _ (by omega) _ (by omega) _ (by omega) (by omega),
    first,second,add_zero]

theorem order_one_reduction (ha : 2 ≤ a) (hd : 2 ≤ d)
    (T : Fin (2*a) → Tournament (Fin (2*d))) (J : Table (Joint (2*a) (2*d)) r s)
    (stages : ∀ i : ℕ, ∀ P : Table (Joint (2*a) (2*d)) r s,
      (∀ f g, J f g = (X - C X)^i * P f g) →
      P ≠ 0 → Stage i T (rows _ _) (cols _ _) P) :
    J = 0 := by
  let _ := charP_genField_zmod2 (2*a+2*d)
  have hx : Function.Injective (rows (2*a) (2*d)) :=
    (genNodes_injective _ (ZMod 2)).comp (Fin.castAdd_injective _ _)
  have hu : Function.Injective (cols (2*a) (2*d)) :=
    (genNodes_injective _ (ZMod 2)).comp (Fin.natAdd_injective _ _)
  apply schedule_descent hd (L:=1) (by omega) T J
  exact fun i P h ne => schedule ha hd hx hu (cols_independent _ _) (stages i P h ne)

#print axioms order_one_reduction
end
end Harborth.EvenStage.OrderOne

