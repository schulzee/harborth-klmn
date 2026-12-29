import EvenStageDivide
import EvenStageLast

/-! Card 202, Lemma 5(e). Starting with the alternating restrictions of J,
construct all column quotients by induction. Diagonal response tests and
the final horizontal square suffice for descent; no quotient is assumed. -/
namespace Harborth.EvenStage.Tri
open Harborth.Paper1 Harborth.Paper2 Harborth.Two Polynomial
noncomputable section
variable {K : Type} [Field K] {a d L r s : ℕ}

lemma truncate (hd : 2 ≤ d) {f : Tri K (2*d)} (h : Width (d-1) f) :
    ∃ Q : BivPoly K (d-1) (d-2), ∀ x y, evalBiv Q x y = value f x y := by
  let u : Fin (d-1+1) → Fin (2*d) := Fin.castLE (by omega)
  let v : Fin (d-2+1) → Fin (2*d) := Fin.castLE (by omega)
  have hu : Function.Injective u := fun _ _ e => Fin.ext (congrArg (Fin.val (n:=2*d)) e)
  have hv : Function.Injective v := fun _ _ e => Fin.ext (congrArg (Fin.val (n:=2*d)) e)
  refine ⟨fun i j => f (u i) (v j),?_⟩
  intro x y
  unfold evalBiv value
  apply Fintype.sum_of_injective u hu
  · intro i out
    apply Finset.sum_eq_zero
    intro j _
    have z : f i j = 0 := by
      by_contra ne
      have hi := (h i j ne).1
      exact out ⟨⟨i.val,by omega⟩,rfl⟩
    rw [z,zero_mul,zero_mul]
  intro i
  apply Fintype.sum_of_injective v hv
  · intro j out
    have z : f (u i) j = 0 := by
      by_contra ne
      have hj := (h (u i) j ne).2
      exact out ⟨⟨j.val,by omega⟩,rfl⟩
    rw [z,zero_mul,zero_mul]
  exact fun _ => rfl

lemma cols_independent (m n : ℕ) : Independent (cols m n) := by
  intro i
  let v : Fin n → Joint m n := fun j => if i=j then 1 else 0
  obtain ⟨D,h⟩ := generic_velocity (n:=m+n) (Fin.addCases (fun _ => 0) v)
  exact ⟨D,fun j => by simp [cols,h,v]⟩

def Start (L : ℕ) (x : Fin (2*a) → K) (d : ℕ) (J : Table K r s) :=
  ∃ f : Fin (2*a) → Tri K (2*d), (∀ b, Sym (f b)) ∧ (∀ b i, f b i i = 0) ∧
    (∀ b i j, f b i j ≠ 0 → i.val+j.val+2 ≤ 2*d) ∧ (∀ b, Width (d+L) (f b)) ∧
    (∀ b u v, evalBiv (row J (x b)) u v = value (f b) u v)

def Layer (L j : ℕ) (x : Fin (2*a) → K) (J : Table K r s) (f : Fin (2*a) → Tri K (2*d)) :=
  (∀ b, Sym (f b)) ∧ (∀ b, Bound (f b)) ∧ (∀ b, Width (d+L-(j+1)) (f b)) ∧
    (∀ b u v, evalBiv (row J (x b)) u v = (u-v)^(j+1) * value (f b) u v)

def Schedule (L : ℕ) (T : Fin (2*a) → Tournament (Fin (2*d)))
    (x : Fin (2*a) → K) (u : Fin (2*d) → K) (J : Table K r s) :=
  (∀ i j, ((J i j).eval X).natDegree < 2*a) ∧ Start L x d J ∧
  ∀ j < L, ∀ f, Layer (d:=d) L j x J f →
    (∀ i < d, ∀ t < 2*a, Z T x u (fun b => value (f b)) i i t = 0) ∧
    (j+1 = L → ∃ Y, S T x u f = horizontalSq x u Y)

variable [CharP K 2] {x : Fin (2*a) → K} {u : Fin (2*d) → K}
    {T : Fin (2*a) → Tournament (Fin (2*d))} {J : Table K r s}

lemma layers (hx : Function.Injective x) (hu : Function.Injective u) (hd : 2 ≤ d)
    (ind : Independent u) (sch : Schedule L T x u J) (j : ℕ) (hj : j ≤ L) :
    ∃ f, Layer (d:=d) L j x J f := by
  induction j with
  | zero =>
    obtain ⟨g,hg,dg,cap,w,eq⟩ := sch.2.1
    have w' : ∀ b, Width (d+L-1+1) (g b) := by rw [Nat.sub_add_cancel (by omega)]; exact w
    choose f sf bf wf ef using fun b => divide (hg b) (cap b) (w' b) (dg b)
    refine ⟨f,sf,bf,wf,fun b v y => ?_⟩
    rw [eq,ef,char2_sub_eq_add,pow_one]
  | succ j ih =>
    obtain ⟨g,hg⟩ := ih (by omega)
    have w : ∀ b, Width (d+L-(j+2)+1) (g b) := by
      rw [show d+L-(j+2)+1 = d+L-(j+1) by omega]
      exact hg.2.2.1
    have step := next_quotient hx hu (by omega) ind T hg.1 hg.2.1 w
      (sch.2.2 j (by omega) g hg).1
    choose f sf bf wf ef using step
    refine ⟨f,sf,bf,wf,fun b v y => ?_⟩
    rw [hg.2.2.2,ef,pow_succ _ (j+1),char2_sub_eq_add,mul_assoc]

lemma schedule_square (hx : Function.Injective x) (hu : Function.Injective u) (hd : 2 ≤ d)
    (ind : Independent u) (hL : 0 < L) (sch : Schedule L T x u J) :
    HasLastSquare L T x u J := by
  obtain ⟨g,hg⟩ := layers hx hu hd ind sch (L-1) (by omega)
  obtain ⟨diag,final⟩ := sch.2.2 (L-1) (by omega) g hg
  obtain ⟨Y,hy⟩ := final (by omega)
  have w : ∀ b, Width (d-1+1) (g b) := by
    rw [show d-1+1 = d+L-(L-1+1) by omega]
    exact hg.2.2.1
  choose f sf bf wf ef using next_quotient hx hu (by omega) ind T hg.1 hg.2.1 w diag
  choose Q hQ using fun b => truncate hd (wf b)
  refine ⟨sch.1,Q,Y,?_,?_⟩
  · intro b v y
    rw [hg.2.2.2,Nat.sub_add_cancel hL,ef,hQ,pow_succ,char2_sub_eq_add,mul_assoc]
  rw [← hy]
  simp only [rawS,liftedRow,hQ,char2_sub_eq_add,ef,S,rowSq,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  have bit : tourEntry (K:=K) ((T b).adj i j)^2 = tourEntry (K:=K) ((T b).adj i j) := by
    unfold tourEntry; split <;> simp
  rw [mul_pow,mul_pow,bit]
  unfold factor
  ring

theorem schedule_descent (hd : 2 ≤ d) (hL : 0 < L)
    (T : Fin (2*a) → Tournament (Fin (2*d))) (J : Table (Joint (2*a) (2*d)) r s)
    (stages : ∀ i : ℕ, ∀ P : Table (Joint (2*a) (2*d)) r s,
      (∀ f g, J f g = (X - C X)^i * P f g) →
      P ≠ 0 → Schedule L T (rows _ _) (cols _ _) P) :
    J = 0 := by
  let _ := charP_genField_zmod2 (2*a+2*d)
  have hx : Function.Injective (rows (2*a) (2*d)) :=
    (genNodes_injective _ (ZMod 2)).comp (Fin.castAdd_injective _ _)
  have hu : Function.Injective (cols (2*a) (2*d)) :=
    (genNodes_injective _ (ZMod 2)).comp (Fin.natAdd_injective _ _)
  apply square_descent (L:=L) hd T J
  exact fun i P h ne => schedule_square hx hu hd (cols_independent _ _) hL (stages i P h ne)

#print axioms schedule_descent
end
end Harborth.EvenStage.Tri

