import ThreeOdd47LiftScaled
namespace Harborth.ThreeOdd47.Slot.Lim
open Finset Matrix Module LinearMap
open Harborth.Even47 (F weight)
open Harborth.EvenStage.OrderOne.Shift Harborth.SplitAll Harborth.Even47.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

abbrev High (a : ℕ) := Fin (a+1) × Fin (a+1)

theorem interpolate {Z : Type} [Field Z] {v : O a → Z} (hv : Function.Injective v)
    (nz : ∀ i, v i ≠ 0) (b : ℕ) (f : O a → Z) :
    ∃ c : High a → Z, ∀ p,
      f p = ∑ i, c i * (v p ^ i.1.val * (v p)⁻¹ ^ (b+i.2.val)) := by
  let M : Matrix (O a) (High a) Z :=
    Matrix.of fun p i => v p ^ i.1.val * (v p)⁻¹ ^ (b+i.2.val)
  have inj : Function.Injective Mᵀ.mulVecLin := by
    apply (injective_iff_map_eq_zero _).mpr
    intro d hd
    have h := vanish_inv hv nz (m:=a+1) (L:=a+1) (by omega) (by omega)
      (fun i => (v i)⁻¹ ^ b * d i) (by
        intro i j
        have z := congrFun hd (i,j)
        simp only [mulVecLin_apply,mulVec,dotProduct,transpose_apply,M,of_apply,pow_add,
          Pi.zero_apply] at z
        rw [← z]
        apply sum_congr rfl;intro p _
        ring)
    exact funext fun p => (mul_eq_zero.mp (show (v p)⁻¹ ^ b * d p = 0 from congrFun h p)).resolve_left
      (pow_ne_zero _ (inv_ne_zero (nz p)))
  have full : LinearMap.range M.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    change M.rank = _
    rw [← rank_transpose,Matrix.rank,finrank_range_of_inj inj]
  obtain ⟨c,hc⟩ := LinearMap.range_eq_top.mp full f
  refine ⟨c,fun p => ?_⟩
  rw [← hc]
  exact sum_congr rfl fun i _ => mul_comm _ _

variable {f : ZVec a b} {u : Vec0 a b} {G : B1 a b 1} {e g h : ℕ}

theorem low_eq (hf : f ∈ spaceB G 0) (he : e ≤ a) (hg : g < b) (hh : h < b) :
    ∃ c : High a → K a b, raw G labB f e g h =
      ∑ i, emb a b (c i) * raw G labB f i.1.val g (b+i.2.val) := by
  obtain ⟨d,eq⟩ := raw_multiplier hf
  obtain ⟨c,hc⟩ := interpolate (xin (a:=a) (h:=b)) x_ne b
    (fun p => x p ^ e * (x p)⁻¹ ^ h)
  refine ⟨c,?_⟩
  have eq' (i : High a) := eq i.1 ⟨g,hg⟩ ⟨b+i.2.val,by omega⟩
  simp only at eq'
  rw [eq ⟨e,by omega⟩ ⟨g,hg⟩ ⟨h,by omega⟩]
  simp only [eq',mul_sum]
  rw [sum_comm (γ:=High a)]
  apply sum_congr rfl; intro p _
  have z := congrArg (emb a b) (hc p)
  simp only [map_mul,map_pow,map_inv₀,map_sum] at z
  rw [z,sum_mul]
  apply sum_congr rfl;intro i _
  ring

theorem low_test (hf : f ∈ spaceB G 0) (k : Normal b f u) (he : e ≤ a) (hg : g < b)
    (hh : h < b) : atB G (lead0 u) e g h = 0 := by
  obtain ⟨c,eq⟩ := low_eq hf he hg hh
  have top (i : High a) : Red
      (eps (K a b)^(2*b-h) * raw G labB f i.1.val g (b+i.2.val)) 0 := by
    have z := raw_red (n:=2*b-h) (h:=b+i.2.val) G k (by omega) (by omega) (by omega) i.1.val g
    simpa [zero_pow (by omega : 2*b-h-b ≠ 0),
      zero_pow (by omega : 2*b-h+(b+i.2.val)-2*b ≠ 0)] using z
  have z := raw_red (n:=2*b-h) (h:=h) G k (by omega) (by omega) (by omega) e g
  have t : Red (eps (K a b)^(2*b-h) * raw G labB f e g h) 0 := by
    rw [eq,mul_sum]
    have r : Red (∑ i, eps (K a b)^(2*b-h) * (emb a b (c i) * raw G labB f i.1.val g (b+i.2.val)))
        (∑ _ : High a, (0 : K a b)) := by
      apply Red.sum;intro i _
      rw [mul_left_comm]
      simpa using (Red.const (c i)).mul (top i)
    simpa using r
  have hz := (z.add t).eq_zero (CharTwo.add_self_eq_zero _)
  simpa [zero_pow (by omega : 2*b-h-b ≠ 0),show 2*b-h+h-2*b=0 by omega,xprod_ne] using hz

#print axioms low_test
theorem high_eq (hf : f ∈ spaceB G 0) (he : e < a) (hg : g < b) (hh : h < a) :
    raw G labB f (e+1) g (a+b-h) = raw G labB f e g (a+b-h-1) := by
  obtain ⟨d,eq⟩ := raw_multiplier hf
  rw [eq ⟨e+1,by omega⟩ ⟨g,hg⟩ ⟨a+b-h,by omega⟩,
    eq ⟨e,by omega⟩ ⟨g,hg⟩ ⟨a+b-h-1,by omega⟩]
  apply sum_congr rfl;intro p _
  simp only
  have nz := (map_ne_zero_iff _ (emb a b).injective).mpr (x_ne p)
  rw [pow_succ,show a+b-h=a+b-h-1+1 by omega,pow_succ _ (a+b-h-1),
    Nat.add_sub_cancel]
  field_simp

theorem atA_xi (G : B1 a b 1) (P : Poly a b) (e g h : ℕ) :
    atA G (xi * P) e g h = atA G P (e+1) g h + atA G P e g (h+1) := by
  simp only [atA,← sum_add_distrib]
  apply sum_congr rfl;intro p _
  apply sum_congr rfl;intro q _
  apply sum_congr rfl;intro s _
  simp [atPair,xi,pow_succ];ring

theorem high_test (hf : f ∈ spaceB G 0) (k : Normal b f u) (he : e < a)
    (hg : g < b) (hh : h < a) :
    (if h+1=a then atB G (lead0 u) e g b else 0) + atA G (xi * wide0 u) e g h = 0 := by
  have r := raw_red (n:=b) (h:=a+b-h) G k le_rfl (by omega) (by omega) (e+1) g
  have s := raw_red (n:=b) (h:=a+b-h-1) G k le_rfl (by omega) (by omega) e g
  rw [high_eq hf he hg hh] at r
  have z := (r.add s).eq_zero (CharTwo.add_self_eq_zero _)
  simp only [Nat.sub_self,pow_zero,mul_one,zero_pow (by omega : b+(a+b-h)-2*b ≠ 0),
    mul_zero,zero_mul,add_zero,show a+b-(a+b-h) = h by omega,
    show a+b-(a+b-h-1) = h+1 by omega] at z
  rw [atA_xi]
  apply (mul_eq_zero.mp (show xprod a b * _ = 0 from ?_)).resolve_left (xprod_ne _ _)
  by_cases eq : h+1=a
  · rw [if_pos eq]
    rw [show a+b-h-1=b by omega,show b+b-2*b=0 by omega,pow_zero,mul_one] at z
    rw [← z];ring
  rw [if_neg eq]
  rw [zero_pow (by omega : b+(a+b-h-1)-2*b ≠ 0),mul_zero,zero_mul,add_zero] at z
  simpa only [mul_add,zero_add] using z

theorem zeroTests (G : B1 a b 1) : ZeroTests G where
  diag u hu p q := by
    obtain ⟨f,hf,k⟩ := representative (S:=spaceB G 0) hu
    exact (lead_eval k p q q).eq_zero (vanB hf.1 p q)
  low u hu _ _ _ he hg hh := by
    obtain ⟨f,hf,k⟩ := representative (S:=spaceB G 0) hu
    exact low_test hf k he hg hh
  high u hu _ _ _ he hg hh := by
    obtain ⟨f,hf,k⟩ := representative (S:=spaceB G 0) hu
    exact high_test hf k he hg hh

#print axioms zeroTests
end
end Harborth.ThreeOdd47.Slot.Lim
