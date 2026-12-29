import PoleCoefficientsLoose
namespace Harborth.PoleCoefficients
open Harborth.EvenStage Harborth.Paper1 Finset
open Harborth.EvenScalar (Deg)
noncomputable section
variable {K : Type} [Field K] {a d i L : ℕ} (D : Data K (2*a+1) (2*d))
    {W : Func K}

lemma alt_loose (h : W ∈ Alternating a d L i) : W ∈ Loose a d L i := by
  suffices Alternating (K:=K) a d L i ≤ Loose a d L i from this h
  apply Submodule.span_le.mpr
  rintro _ ⟨f,e,g,t,w,rfl⟩
  unfold Allowed Fits at w
  exact Submodule.add_mem _ (loose_mono (by unfold LeftCaps; omega))
    (loose_mono (by unfold LeftCaps; omega))

lemma alt_flip (h : W ∈ Alternating a d L i) : EvenStage.flip W = W := by
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨f,e,g,t,_,rfl⟩ := h
    funext u s v y
    change mono f e g t v y u s + mono g t f e v y u s = _
    simp only [Pi.add_apply,mono]; ring
  | zero => rfl
  | add _ _ _ _ h k => rw [map_add,h,k]
  | smul _ _ _ h => rw [map_smul,h]

lemma divide_loose (h : W ∈ Loose a d L i) :
    ∃ V ∈ Loose a d L (i+1), ∀ u s v y, W u s v y-W v s v y = (u-v)*V u s v y := by
  have basis (f e g t : ℕ) (cap : LeftCaps a d L i f e g t) :
      ∃ V ∈ Loose (K:=K) a d L (i+1), ∀ u s v y,
        mono f e g t u s v y - mono f e g t v s v y = (u-v)*V u s v y := by
    induction f generalizing g with
    | zero => exact ⟨0,Submodule.zero_mem _,by simp [mono]⟩
    | succ f ih =>
      unfold LeftCaps at cap
      obtain ⟨V,hv,w⟩ := ih (g+1) (by unfold LeftCaps; omega)
      refine ⟨V+mono f e g t,Submodule.add_mem _ hv (loose_mono (by unfold LeftCaps; omega)),?_⟩
      intro u s v y
      simp only [Pi.add_apply,mul_add,← w,mono]
      ring
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨p,q,h,rfl⟩ := h
    exact basis _ _ _ _ h
  | zero => exact ⟨0,Submodule.zero_mem _,by simp⟩
  | add _ _ _ _ h k =>
    obtain ⟨V,hv,x⟩ := h
    obtain ⟨U,hu,y⟩ := k
    refine ⟨V+U,Submodule.add_mem _ hv hu,?_⟩
    intros; simp only [Pi.add_apply,mul_add,← x,← y]; ring
  | smul c _ _ h =>
    obtain ⟨V,hv,x⟩ := h
    refine ⟨c • V,Submodule.smul_mem _ _ hv,?_⟩
    intro u s v y
    simp only [Pi.smul_apply,smul_eq_mul]
    linear_combination c * x u s v y

lemma loose_degrees (w : W ∈ Loose a d L i) (s v y : K) :
    Deg (2*d-2) (fun u => W u s u y) ∧ Deg (2*d-2) (fun u => W u s v y) ∧
      Deg (2*d-2) (fun u => W v y u s) := by
  have aux (f : ℕ) (c : K) (hf : f+2 ≤ 2*d) : Deg (2*d-2) (fun u => u^f*c) :=
    (Deg.power _).mul (Deg.konst (a:=0) _) (by omega)
  induction w using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨f,e⟩,⟨g,t⟩,cap,rfl⟩ := h
    simp only [LeftCaps,mon,mono] at *
    refine ⟨?_,?_,?_⟩
    · convert aux (f.val+g.val) (s^e.val*y^t.val) (by omega) using 1
      funext u; ring
    · convert aux f.val (s^e.val*v^g.val*y^t.val) (by omega) using 1
      funext u; ring
    · convert aux g.val (v^f.val*y^e.val*s^t.val) (by omega) using 1
      funext u; ring
  | zero => exact ⟨Deg.konst _,Deg.konst _,Deg.konst _⟩
  | add _ _ _ _ x y => exact ⟨x.1.add y.1,x.2.1.add y.2.1,x.2.2.add y.2.2⟩
  | smul c _ _ x =>
    have t := Deg.konst (a:=0) c
    simp only [Pi.smul_apply,smul_eq_mul]
    exact ⟨t.mul x.1 (by omega),t.mul x.2.1 (by omega),t.mul x.2.2 (by omega)⟩

open Polynomial in
lemma interpolate_zero {n : ℕ} {x : Fin n → K} (hx : Function.Injective x)
    {f : K → K} (h : Deg (n-1) f) (hn : 0 < n) (z : ∀ i, f (x i) = 0) (b : K) : f b = 0 := by
  obtain ⟨P,hp,h⟩ := h
  have eq : P = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hx
    (fun i => (h _).trans (z i)) (by rw [Fintype.card_fin]; omega)
  rw [← h,eq,eval_zero]

open Polynomial in
lemma divide [CharP K 2] (hd : 1 ≤ d) (w : W ∈ Alternating a d L i)
    (z : ∀ j s y, W (D.u j) s (D.u j) y = 0) :
    ∃ V ∈ Loose a d L (i+1), W = (fun u s v y => (u-v)*V u s v y) ∧
      EvenStage.flip V = V := by
  have hw := alt_loose w
  obtain ⟨V,hv,h⟩ := divide_loose hw
  have eq (u s v y) : W u s v y = (u-v)*V u s v y := by
    have e := interpolate_zero D.hu ((loose_degrees hw s v y).1.mono
      (show 2*d-2 ≤ 2*d-1 by omega)) (by omega) (fun j => z j s y) v
    simpa only [e,sub_zero] using h u s v y
  refine ⟨V,hv,by funext u s v y; exact eq u s v y,?_⟩
  funext u s v y
  change V v y u s = V u s v y
  obtain ⟨P,hp,p⟩ := (loose_degrees hv s v y).2.1
  obtain ⟨Q,hq,q⟩ := (loose_degrees hv s v y).2.2
  have zero : (X - C v) * (Q-P) = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ D.hu
    · intro j
      have e : W v y (D.u j) s = W (D.u j) s v y := by
        exact congrFun (congrFun (congrFun (congrFun (alt_flip w) (D.u j)) s) v) y
      rw [eq,eq] at e
      rw [eval_mul,eval_sub,eval_X,eval_C,eval_sub,p,q,mul_sub,sub_eq_zero]
      rw [show v-D.u j = D.u j-v by rw [CharTwo.sub_eq_add,CharTwo.sub_eq_add,add_comm]] at e
      exact e
    · rw [Fintype.card_fin]
      exact lt_of_le_of_lt natDegree_mul_le (by
        rw [natDegree_X_sub_C]; have := natDegree_sub_le Q P; omega)
  have e := sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (X_sub_C_ne_zero v))
  exact (q u).symm.trans ((congrArg (Polynomial.eval u) e).trans (p u))

#print axioms divide
end
end Harborth.PoleCoefficients
