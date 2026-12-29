import PoleCoefficientsDetector
namespace Harborth.PoleCoefficients
open Harborth.EvenStage Harborth.Paper1 Finset
noncomputable section
variable {K : Type} [Field K] {a d i : ℕ}

def Fits (a d i f e g h : ℕ) :=
  f+g+i+2 ≤ 2*d ∧ e+h+2 ≤ 2*a ∧ f+h+i+3 ≤ a+d ∧ e+g+i+3 ≤ a+d ∧ e ≤ a ∧ h ≤ a

def Room (a d i : ℕ) : Submodule K (Func K) :=
  Submodule.span K {W | ∃ f e g h, Fits a d i f e g h ∧ W = mono f e g h}

def Product (a d : ℕ) : Submodule K (Func K) :=
  Submodule.span K {W | ∃ f e g h : ℕ, f+g+4 ≤ 4*d ∧ e+h+4 ≤ 4*a ∧
    f+h+6 ≤ 2*a+2*d ∧ e+g+6 ≤ 2*a+2*d ∧ W = mono f e g h}

lemma product_room {W N : Func K} (hW : W ∈ Room a d i) (hN : N ∈ Room a d i) :
    W * N ∈ Product a d := by
  induction hW using Submodule.span_induction with
  | mem M hm =>
    obtain ⟨f,e,g,h,hw,rfl⟩ := hm
    induction hN using Submodule.span_induction with
    | mem N hn =>
      obtain ⟨r,k,t,l,hn,rfl⟩ := hn
      unfold Fits at hw hn
      apply Submodule.subset_span
      refine ⟨f+r,e+k,g+t,h+l,by omega,by omega,by omega,by omega,?_⟩
      funext u s v y
      simp only [mono,Pi.mul_apply,pow_add]; ring
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ x y => rw [mul_add]; exact Submodule.add_mem _ x y
    | smul c _ _ x => rw [mul_smul_comm]; exact Submodule.smul_mem _ c x
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ x y => rw [add_mul]; exact Submodule.add_mem _ x y
  | smul c _ _ x => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c x

variable (D : Data K (2*a+1) (2*d))

lemma column_exchange {P : Pairing K (2*a+1) (2*d)} (ho : orthogonal D.matrix)
    (adj : Adjacency D.matrix) (hp : Path P) {F : Func K} (h : F ∈ Product a d) :
    D.defect P (fun u s v y => v*(s-y)*F u s v y) = 0 := by
  let T := (D.defect P).comp (LinearMap.mul K (Func K) (fun _ s v y => v*(s-y)))
  suffices Product (K:=K) a d ≤ LinearMap.ker T from this h
  apply Submodule.span_le.mpr
  rintro _ ⟨f,e,g,h,h1,h2,h3,h4,rfl⟩
  have eq : (fun (_ : K) s v y => v*(s-y)) * mono f e g h =
      mono f (e+1) (g+1) h - mono f e (g+1) (h+1) := by
    funext u s v y
    simp only [Pi.mul_apply,Pi.sub_apply,mono,pow_succ]; ring
  simp only [SetLike.mem_coe,LinearMap.mem_ker,T,LinearMap.comp_apply,LinearMap.mul_apply',
    eq,map_sub]
  rw [D.defect_mono ho adj hp (by omega) (by omega) (by omega) (by omega),
    D.defect_mono ho adj hp (by omega) (by omega) (by omega) (by omega),sub_zero]

lemma unrestricted {F : Func K} (h : F ∈ Product a d) (u : K) :
    ∑ p, ∑ q, lagrangeWeight D.x p * lagrangeWeight D.x q * D.x q *
      F u (D.x p) u (D.x q) = 0 := by
  induction h using Submodule.span_induction with
  | mem M hm =>
    obtain ⟨f,e,g,t,_,h2,_,_,rfl⟩ := hm
    trans (u^f*u^g) * (∑ p, lagrangeWeight D.x p * D.x p ^ e) *
      (∑ q, lagrangeWeight D.x q * D.x q ^ (t+1))
    · conv_rhs => lhs; rw [Finset.mul_sum]
      rw [Finset.sum_mul]
      refine sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      exact sum_congr rfl fun q _ => by unfold mono; ring
    rcases le_or_gt (e+1) (2*a) with he|he
    · rw [power_sum D.hx _ (by omega),if_neg (by omega),mul_zero,zero_mul]
    · rw [power_sum D.hx (t+1) (by omega),if_neg (by omega),mul_zero]
  | zero => simp
  | add _ _ _ _ x y => simp only [Pi.add_apply,mul_add,sum_add_distrib,x,y,add_zero]
  | smul c M _ x =>
    rw [← mul_zero c,← x]
    simp only [Finset.mul_sum,Pi.smul_apply,smul_eq_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
end
end Harborth.PoleCoefficients
