import TwoEven47EndDivisionSamples
namespace Harborth.TwoEven47.Inject.Division
open MvPolynomial Finset
open Harborth.Even47 (B1 K A s u weight velocity)
open Harborth.Even47.Ordered (weight_nonzero s_injective u_injective)
noncomputable section
variable {a b i j : ℕ} {G : B1 a b} {T : Tail a b} {J f g : Poly a b}
set_option maxHeartbeats 750000

variable {H : Ready G T J}
def lower : Poly a b →ₗ[K a b] Poly a b :=
  onMono fun x y s t => if x < s then mono x y s t else 0

def equal : Poly a b →ₗ[K a b] Poly a b :=
  onMono fun x y s t => if x = s then mono x y s t else 0

theorem split_polynomial (f : Poly a b) :
    f = lower f + rho (lower (rho f)) + equal f := by
  induction f using by_mono with
  | h x y s t =>
    simp only [rho_mono,lower,equal,onMono_apply]
    rcases lt_trichotomy x s with l|e|g
    · rw [if_pos l,if_neg l.not_gt,if_neg l.ne,map_zero,add_zero,add_zero]
    · simp [e]
    · rw [if_neg g.not_gt,if_pos g,if_neg g.ne',rho_mono,zero_add,add_zero]
  | z => simp
  | add f g i k =>
    simp only [map_add]
    apply Eq.trans (congrArg₂ (· + ·) i k)
    ac_rfl
  | scale c f i =>
    simp only [map_smul,← smul_add]
    exact congrArg (c • ·) i

def under (a : ℕ) : Pred := fun x _ s t => x+s+1 < 2*a ∧ t=0

theorem lower_mem {P : Pred} (h : f ∈ span a b P) : lower f ∈ span a b P := by
  apply span_map _ h
  intro x y s t m
  rw [lower,onMono_apply]
  split
  · exact mono_mem m
  exact Submodule.zero_mem _

theorem Valid.equal_zero (v : Valid H j) (h : f ∈ span a b (under a)) :
    col G (term H j * equal f) = 0 := by
  induction h using Submodule.span_induction with
  | mem f m =>
    obtain ⟨x,y,s,t,p,rfl⟩ := m
    rw [equal,onMono_apply]
    split
    · next e =>
      subst s
      unfold under at p
      rw [p.2,show (mono x y x 0 : Poly a b) = mono x 0 x 0 * mono 0 y 0 0 by simp [mono_mul],
        ← mul_assoc]
      apply col_extend
      intro i hi
      have u := v.tests x (by omega) x (by omega) (min i b) (by omega) (i-b) (by omega)
      rw [CharTwo.add_self_eq_zero,zero_mul,map_zero] at u
      rw [mul_comm,← col_py G (mono x (i-b) x (min i b)),py,onMono_apply,
        show i-b+min i b=i by omega,Nat.sub_zero,Nat.min_zero,mul_comm] at u
      simpa only [mul_assoc,mono_mul,Nat.add_zero,Nat.zero_add] using u
    · simp
  | zero => simp
  | add _ _ _ _ i k => rw [map_add,mul_add,map_add,i,k,zero_add]
  | smul _ _ _ i => rw [map_smul,mul_smul_comm,map_smul,i,smul_zero]

theorem Valid.symmetric_vanish (v : Valid H j) (h : f ∈ span a b (under a)) (s : rho f = f) :
    col G (term H j * f) = 0 := by
  have m : term H j * lower f ∈ span a b (small a) :=
    span_mul (line H j).property (lower_mem h) (by unfold bounds under small; intros; omega)
  have u := col_symm G m (show xi ∣ term H j from ⟨_,v.eq⟩) v.symm
  conv_lhs => enter [2,2]; rw [split_polynomial f,s]
  rw [mul_add,mul_add,map_add,map_add,v.equal_zero h,u,CharTwo.add_self_eq_zero,zero_add]

set_option maxHeartbeats 800000 in
theorem Valid.diagonal_moment (v : Valid H j) (i : ℕ) :
    diagRead (X 0 * mono 0 i 0 0 * (term H (j+1))^2) = 0 := by
  let Y : Poly a b := mono 0 i 0 0
  let K' := term H (j+1)
  have hK : K' ∈ span a b (bounds a b (j+1)) := (line H (j+1)).property
  have hY : Y ∈ span a b (fun x _ s t => x=0 ∧ s=0 ∧ t=0) := mono_mem ⟨rfl,rfl,rfl⟩
  have rY : rho Y = Y := rho_mono _ _ _ _
  have rK : rho K' = K' := v.next_symm
  have z := v.symmetric_vanish (span_mul hY hK (by unfold bounds under; intros; omega))
    (by rw [map_mul,rY,rK])
  have m : X 0 * Y * K'^2 ∈ span a b (small a) := by
    have x : (X 0 : Poly a b) ∈ span a b (fun x _ s _ => x+s = 1) := by
      simpa [mono] using (mono_mem (a:=a) (b:=b) (P:=fun x _ s _ => x+s=1)
        (x:=1) (y:=0) (s:=0) (t:=0) rfl)
    have ny : X 0 * Y ∈ span a b (fun x _ s _ => x+s = 1) := span_mul x hY (by intros; omega)
    rw [sq]
    apply span_mul ny
      (span_mul (R:=fun x _ s _ => x+s+4 < 4*a) hK hK (by unfold bounds; intros; omega))
    unfold small; intros; omega
  rw [← col_sum G m,← map_add,map_mul rho,map_mul rho,map_pow rho,rY,rK,
    show rho (X 0 : Poly a b) = X 2 by simp [rho,rename_X],← add_mul,← add_mul]
  rw [v.eq] at z
  convert z using 2
  unfold xi K' Y
  ring


theorem interpolate_diag (h : f ∈ span a b (bounds a b j))
    (z : ∀ p q, tab f q p q p = 0) : px 0 f = 0 := by
  classical
  by_cases nz : f = 0
  · simp [nz]
  obtain ⟨n,hn⟩ := support_nonempty.mpr nz
  have sz := span_iff.mp h n hn
  unfold bounds at sz
  have ha : 0 < a := by omega
  have hb : 0 < b := by omega
  have h' : px 0 f ∈ span a b (fun x y s t => x ≤ 2*a-1 ∧ y ≤ 2*b-1 ∧ s=0 ∧ t=0) := by
    apply span_map (px 0) h
    intro x y s t m
    rw [px,onMono_apply]; apply mono_mem; unfold bounds at m; omega
  let D : Fin 4 → Finset (K a b) := ![univ.image s,univ.image u,{0},{0}]
  apply eq_zero_of_eval_zero_at_prod_finset _ D
  · have bound : ∀ i : Fin 4, degreeOf i (px 0 f) ≤ ![2*a-1,2*b-1,0,0] i := by
      intro i
      apply degreeOf_le_iff.mpr
      intro m hm
      obtain ⟨u,v,w,l⟩ := span_iff.mp h' m hm
      fin_cases i <;> simp [u,v,w,l]
    intro i
    apply lt_of_le_of_lt (bound i)
    fin_cases i <;> simp [D,card_image_of_injective _ s_injective,card_image_of_injective _ u_injective,A] <;> omega
  · intro t ht
    obtain ⟨p,_,hp⟩ := mem_image.mp (show t 0 ∈ univ.image s from ht 0)
    obtain ⟨q,_,hq⟩ := mem_image.mp (show t 1 ∈ univ.image u from ht 1)
    rw [← z p q,← aeval_eq_eval]
    rw [tab_apply]
    clear z h' nz hn
    induction h using Submodule.span_induction with
    | mem f m =>
      obtain ⟨i,k,l,r,m,rfl⟩ := m
      rw [px,onMono_apply,m.2.2]
      simp [mono,pow_add,← hp,← hq]; ring
    | zero => simp
    | add _ _ _ _ i k => rw [map_add,map_add,map_add,i,k]
    | smul _ _ _ i => rw [map_smul,map_smul,map_smul,i]

theorem alternation (H : Ready G T J) : Alternation H := by
  intro j v
  exact interpolate_diag (line H (j+1)).property (diagonal_samples v.diagonal_moment)


#print axioms alternation
end
end Harborth.TwoEven47.Inject.Division
