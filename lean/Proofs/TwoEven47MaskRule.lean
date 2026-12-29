import TwoEven47MaskCol
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 Finset MvPolynomial
noncomputable section
variable {a b : ℕ} {J f : Poly a b}

open Harborth.Even47.Path
open Harborth.TwoEven47.Positive (bit)

def spoke (G : B1 a b) : Kernel (K a b) a b :=
  fun p i r q => bit G p i (.inl r) + bit G p i (.inr q)

lemma spoke_flip (G : B1 a b) (p : A a) (i : A b) (r : A a) (q : A b) :
    via G p i r q + spoke G r q p i =
      algebraMap F (K a b) (if p = r then 1 else 0) +
      algebraMap F (K a b) (if i = q then 1 else 0) := by
  unfold via spoke bit
  rw [add_add_add_comm,← map_add,← map_add]
  congr 2
  · by_cases h : p=r
    · subst r
      rw [G.incident _ _ (by simp) (by simp [ends]),if_pos rfl]
    rw [G.separate _ _ (by simp [ends,Ne.symm h]),CharTwo.add_self_eq_zero,if_neg h]
  by_cases h : i=q
  · subst q
    rw [G.incident _ _ (by simp) (by simp [ends]),if_pos rfl]
  rw [G.separate _ _ (by simp [ends,Ne.symm h]),CharTwo.add_self_eq_zero,if_neg h]

lemma spoke_pair (G : B1 a b) (x y : Path.Grid (K a b) a b) (h : cycle x ∨ cycle y) :
    pair (via G) x y = pair (spoke G) y x := by
  apply sub_eq_zero.mp
  rw [CharTwo.sub_eq_add]
  rcases h with hx|hy
  · rw [exchange]
    unfold pair
    rw [← add_grid]
    apply sum_eq_zero; intro r _
    apply sum_eq_zero; intro q _
    apply mul_eq_zero_of_right
    dsimp only
    rw [← add_grid]
    simp only [spoke_flip]
    exact separated hx (fun p => algebraMap F _ (if p=r then 1 else 0))
      (fun i => algebraMap F _ (if i=q then 1 else 0))
  rw [exchange (spoke G)]
  unfold pair
  rw [← add_grid]
  apply sum_eq_zero; intro p _
  apply sum_eq_zero; intro i _
  apply mul_eq_zero_of_right
  dsimp only
  rw [← add_grid]
  simp only [spoke_flip]
  exact separated hy (fun r => algebraMap F _ (if p=r then 1 else 0))
    (fun q => algebraMap F _ (if i=q then 1 else 0))

#print axioms spoke_pair
lemma M_mono (G : B1 a b) (i j k l : ℕ) :
    M G (mono i j k l) = pair (spoke G) (mon s u i j) (mon s u k l) := by
  change Positive.M G (tab _) = _
  rw [tab_mono,← Ordered.mono_sum (spoke G) ⟨j,i,l,k⟩]
  simp only [Positive.M,LinearMap.coe_mk,AddHom.coe_mk,Positive.w,spoke,mul_assoc]

lemma mask_mono (G : B1 a b) (i j k l : ℕ) (h : i+k < 4*a-2 ∧ j+l < 4*b-2 ∧
    i+l < 2*a+2*b-2 ∧ j+k < 2*a+2*b-2) :
    R G (mono i j k l) = M G (mono i j k l) + M G (rev (mono i j k l)) := by
  have ht : short a b i j ∨ short a b k l := by unfold short;omega
  have c : cycle (mon (s (a:=a) (d:=b)) u i j) ∨ cycle (mon (s (a:=a) (d:=b)) u k l) :=
    ht.imp (fun t => mon_cycle Ordered.s_injective Ordered.u_injective t.1 t.2)
      (fun t => mon_cycle Ordered.s_injective Ordered.u_injective t.1 t.2)
  rw [rev_mono,M_mono,M_mono]
  change Ordered.slotSum G (tab _) = _
  rw [Ordered.slotSum,tab_mono,Ordered.mono_sum]
  rw [Path.split G _ _ c,spoke_pair G _ _ c,spoke_pair G _ _ c.symm,add_comm]

theorem mask_all (G : B1 a b) (hf : f ∈ four a b (4*a-2) (4*b-2) (2*a+2*b-2) (2*a+2*b-2)) :
    R G f = M G f + M G (rev f) := by
  unfold four span at hf
  induction hf using Submodule.span_induction with
  | mem x h =>
    obtain ⟨i,j,k,l,h,rfl⟩ := h
    exact mask_mono G i j k l h
  | zero => simp [rev]
  | add x y _ _ h k =>
    rw [map_add,h,k,show rev (x+y) = rev x + rev y by simp [rev],map_add,map_add]
    ring
  | smul c x _ h =>
    rw [map_smul,h,show rev (c • x) = c • rev x by simp [rev],map_smul,map_smul,smul_add]

theorem mask_rule (G : B1 a b) (hf : f ∈ four a b (4*a-2) (4*b-2) (2*a+2*b-2) (2*a+2*b-2))
    (_hx : xi ∣ f) : R G f = M G f + M G (rev f) := mask_all G hf

#print axioms mask_rule
end
end Harborth.TwoEven47.Inject
