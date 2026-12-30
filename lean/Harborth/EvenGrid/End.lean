import Mathlib.Combinatorics.Nullstellensatz
import Harborth.Count.Common.Slot
import Harborth.EvenGrid.Division

/-!
# Injectivity for an even grid: End
Paper: Section `sec:even`, Proposition `prop:inj`.
Parts: DivisionCancel, EndDivisionSamples, EndDivisionAlternation, EndDivisionPatch,
EndDivisionHalf, EndDivisionRead, EndDivision, Derivative, .... Last result: `start_id`.
-/

/-! ### DivisionCancel -/
section
namespace Harborth.EvenGrid.Inject.Division
open Harborth.Common (B1 K A)
open MvPolynomial Finset
noncomputable section
variable {a b j : ℕ} {G : B1 a b} {T : Tail a b} {J f g : Poly a b}

theorem direct (H : Regular G T) (j : ℕ) :
    ∑ r ∈ range (2*j), test G T (r+1) (coeffs T (2*j-(r+1))) =
      M G (xi * X 3 * shift T j ^ 2) + test G T (2*j) (shift T 0) := by
  have c := center_sum (fun i => shift T i * shift T (2*j-i)) j (by
    intro p q e; rw [show 2*j-p=q by omega,show 2*j-q=p by omega,mul_comm])
  rw [sum_range_succ',Nat.sub_zero,show 2*j-j=j by omega,mul_comm (shift T 0)] at c
  have z := mirror (fun r => shift T (r+1) * (theta * next T (2*j-(r+1)))) j (by
    intro p q e
    rw [show 2*j-(p+1)=q by omega,show 2*j-(q+1)=p by omega,shift_next H p,shift_next H q]
    ring)
  have e (i : ℕ) : coeffs T i = shift T i + theta * next T i := by
    rw [step H i,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  unfold test
  simp only [mul_assoc (xi * X 3)]
  rw [← map_sum,← mul_sum]
  simp only [e,mul_add (shift T _),sum_add_distrib,z,add_zero]
  rw [sq,← c,mul_add,map_add,add_assoc,CharTwo.add_self_eq_zero,add_zero]

set_option maxHeartbeats 750000 in
theorem reflected_term (H : Regular G T) (r i : ℕ) :
    test G T (r+1) (rev (coeffs T i)) =
    test G T (r+1) (rev (shift T i)) + M G (xi * X 1 * shift T r * rev (shift T (i+1))) := by
  have z := free_rev (j:=i+1) H (by omega)
    (span_mono (by intros; omega) (coeffs_mem H r))
  have ha : rev (shift T i) = rev (coeffs T i) + theta * rev (next T i) := by
    rw [step H i]
    simp only [rev,theta,v,map_add,map_mul,rename_X,show flip 0=2 from rfl,
      show flip 1=3 from rfl,show flip 2=0 from rfl,show flip 3=1 from rfl]
    ring
  have hb : rev (shift T (i+1)) = X 3 * rev (next T i) := by
    rw [shift_next H,rev,map_mul,rename_X]; rfl
  unfold test
  rw [← add_zero (M G (_ * rev (coeffs T i))),← z,← map_add,← map_add,
    ha,hb,step H r,shift_next H r]
  congr 1
  ring_nf
  simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]

theorem telescope {k : Type} [CommRing k] [CharP k 2] (f : ℕ → k) (n : ℕ) :
    ∑ i ∈ range n, (f (i+1) + f i) = f n + f 0 := by
  induction n with
  | zero => simp [CharTwo.add_self_eq_zero]
  | succ n ih =>
    rw [sum_range_succ,ih,add_comm (f (n+1)),add_add_add_comm,CharTwo.add_self_eq_zero,
      zero_add,add_comm]

theorem reflected (H : Regular G T) (n : ℕ) (hn : 0 < n) :
    ∑ r ∈ range n, test G T (r+1) (rev (coeffs T (n-(r+1)))) =
      test G T n (rev (shift T 0)) + M G (xi * X 1 * shift T 0 * rev (shift T n)) := by
  let F (r : ℕ) := if r=0 then M G (xi * X 1 * shift T 0 * rev (shift T n))
    else test G T r (rev (shift T (n-r)))
  have e : F n = test G T n (rev (shift T 0)) := by simp [F,hn.ne']
  rw [← e,show M G (xi * X 1 * shift T 0 * rev (shift T n)) = F 0 from rfl,← telescope]
  refine sum_congr rfl fun r h => ?_
  have l := mem_range.mp h
  rw [reflected_term H,show F (r+1) = test G T (r+1) (rev (shift T (n-(r+1)))) by simp [F],
    show n-(r+1)+1=n-r by omega]
  congr 1
  by_cases z : r=0
  · simp [F,z]
  unfold F
  rw [if_neg z,test,← CharTwo.add_eq_zero,← map_add]
  apply Eq.trans _ (cross (i:=r) (j:=n-r) H (by omega) (by omega))
  congr 1
  unfold wz xi
  ring

end
end Harborth.EvenGrid.Inject.Division
end

/-! ### EndDivisionSamples -/
section
namespace Harborth.EvenGrid.Inject.Division
open MvPolynomial Finset
open Harborth.Common (B1 K A s u weight velocity)
open Harborth.Common.Ordered (weight_nonzero s_injective u_injective)
noncomputable section
variable {a b i j : ℕ} {G : B1 a b} {T : Tail a b} {J f g : Poly a b}
set_option maxHeartbeats 750000

def diagRead (f : Poly a b) : K a b :=
  ∑ i, weight u i ^ 2 * ∑ p, weight s p ^ 2 * tab f i p i p

theorem prod_deriv {k : Type} [Field k] [CharP k 2] (D : Common.Velocity k) (x u : k) :
    D (x * u^2) = u^2 * D x := by
  rw [D.leibniz,Brackets.d_sq,smul_zero,zero_add,smul_eq_mul]

theorem separate_x (u : A a → K a b) (h : ∑ p, s p * (u p)^2 = 0) (i : A a) : u i = 0 := by
  let v : Common.T a b ⊕ Common.T a b → K a b := fun t => if t = .inl (.inl i) then 1 else 0
  obtain ⟨D,d⟩ := velocity v
  have e (p : A a) : D (s p) = if p=i then 1 else 0 := by
    have r := d (.inl (.inl p))
    simp only [v,Sum.inl.injEq] at r
    exact r
  have r := congrArg D h
  simp only [map_sum,prod_deriv,e,mul_zero,mul_ite,
    mul_one,sum_ite_eq',mem_univ,if_true,map_zero] at r
  exact sq_eq_zero_iff.mp r

lemma powers (w : A b → K a b) (h : ∀ i < 2*b, ∑ q, u q^i * w q = 0) (q : A b) : w q = 0 :=
  congrFun (show w = 0 by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero u_injective
    intro n
    simpa only [mul_comm] using h n.val n.isLt) q

lemma diagonal_samples (h : ∀ i, diagRead (X 0 * mono 0 i 0 0 * f^2) = 0)
    (p : A a) (q : A b) : tab f q p q p = 0 := by
  let w (q : A b) (p : A a) := weight s p * tab f q p q p
  have d := powers (a:=a) (b:=b) (fun q => weight u q ^ 2 * ∑ p, s p * (w q p)^2)
    (by
      intro i _
      rw [← h i,diagRead]
      simp only [mul_sum]
      refine sum_congr rfl fun q _ => sum_congr rfl fun p _ => ?_
      simp [w,tab_apply,mono];ring)
  have e := (mul_eq_zero.mp (d q)).resolve_left (pow_ne_zero _ (weight_nonzero u_injective q))
  exact (mul_eq_zero.mp (separate_x _ e p)).resolve_left (weight_nonzero s_injective _)

lemma col_extend (G : B1 a b) (f : Poly a b)
    (h : ∀ i < 2*b, col G (f * mono 0 i 0 0) = 0)
    (j : ℕ) : col G (f * mono 0 j 0 0) = 0 := by
  let w (q : A b) := weight u q ^ 2 *
    ∑ p, ∑ r ∈ univ.erase p, weight s p * weight s r * Common.Path.entry G p q r q * tab f q p q r
  have v (i : ℕ) : col G (f * mono 0 i 0 0) = ∑ q, u q^i * w q := by
    simp only [col_apply,w,mul_sum]
    refine sum_congr rfl fun q _ => sum_congr rfl fun p _ => sum_congr rfl fun r _ => ?_
    simp [tab_apply,mono];ring
  have z := powers w (by intro i hi; rw [← v,h i hi])
  simp [v,z]

def small (a : ℕ) : Pred := fun x _ z _ => x+z+2 < 4*a

lemma col_sum_rev (G : B1 a b) (h : f ∈ span a b (small a)) :
    col G f + col G (rev f) = diagRead f := by
  rw [← map_add,col_apply,diagRead]
  refine sum_congr rfl fun i _ => congrArg (_ * ·) ?_
  simp only [map_add,tab_rev,Pi.add_apply,Common.Ordered.rev]
  rw [Common.Ordered.column_swap G i (fun p r => tab f i p i r)]
  apply CharTwo.add_eq_zero.mp
  rw [← sum_add_distrib]
  simp only [sq,sum_erase_add _ _ (mem_univ _)]
  induction h using Submodule.span_induction with
  | mem f m =>
    obtain ⟨x,y,z,t,k,rfl⟩ := m
    have hz := Common.double_power (s_injective (a:=a) (d:=b)) (s_injective (a:=a) (d:=b))
      (b:=z) (c:=x) (by rw [Fintype.card_fin];unfold small at k; omega)
    rw [← mul_zero (u (a:=a) i ^ y * u i ^ t),← hz]
    simp only [sum_mul,mul_sum,tab_mono,Common.Ordered.mono]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  | zero => simp
  | add _ _ _ _ e g => simp only [map_add,Pi.add_apply,mul_add,sum_add_distrib,e,g,zero_add]
  | smul c _ _ e => simp only [map_smul,Pi.smul_apply,mul_smul_comm,← smul_sum,e,smul_zero]

lemma diagRead_zero (d : diag f = 0) : diagRead f = 0 := by
  have h (i : A b) (p : A a) : tab f i p i p = 0 := by
    have e := congrArg (aeval (![s p,u i,s p,u i] : Fin 4 → K a b)) d
    rw [diag,aeval_rename,map_zero] at e
    rw [tab_apply]
    rw [show (![s p,u i,s p,u i] : Fin 4 → K a b) ∘ ![0,1,0,1] =
        ![s p,u i,s p,u i] by funext j;fin_cases j <;> rfl] at e
    exact e
  simp [diagRead,h]

theorem col_rev (G : B1 a b) {f : Poly a b}
    (h : f ∈ span a b (fun x _ s _ => x+s+2 < 4*a)) (d : diag f = 0) :
    col G (rev f) = col G f :=
  (CharTwo.add_eq_zero.mp ((col_sum_rev G h).trans (diagRead_zero d))).symm

lemma col_sum (G : B1 a b) (h : f ∈ span a b (small a)) :
    col G f + col G (rho f) = diagRead f := by
  rw [← col_sum_rev G h]
  have e : col G (rho f) = col G (rev f) := by
    have eq (p r : A a) (i : A b) :
        (![s p,u i,s r,u i] : Fin 4 → K a b) ∘ ![2,1,0,3] =
        ![s p,u i,s r,u i] ∘ flip := by funext j;fin_cases j <;> rfl
    simp only [col_apply,tab_apply,rev,rho,aeval_rename,eq]
  rw [e]

lemma col_symm (G : B1 a b) (h : f*g ∈ span a b (small a))
    (d : xi ∣ f) (z : rho f = f) : col G (f*g) = col G (f*rho g) := by
  have q := col_sum G h
  have hd : diag (f*g) = 0 := by
    obtain ⟨k,rfl⟩ := d
    simp [diag,xi,CharTwo.add_self_eq_zero]
  rw [map_mul rho,z,diagRead_zero hd,CharTwo.add_eq_zero] at q
  exact q

end
end Harborth.EvenGrid.Inject.Division
end

/-! ### EndDivisionAlternation -/
section
namespace Harborth.EvenGrid.Inject.Division
open MvPolynomial Finset
open Harborth.Common (B1 K A s u weight velocity)
open Harborth.Common.Ordered (weight_nonzero s_injective u_injective)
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
    span_mul (EvenGrid.Inject.Division.line H j).property (lower_mem h) (by unfold bounds under small; intros; omega)
  have u := col_symm G m (show xi ∣ term H j from ⟨_,v.eq⟩) v.symm
  conv_lhs => enter [2,2]; rw [split_polynomial f,s]
  rw [mul_add,mul_add,map_add,map_add,v.equal_zero h,u,CharTwo.add_self_eq_zero,zero_add]

set_option maxHeartbeats 800000 in
theorem Valid.diagonal_moment (v : Valid H j) (i : ℕ) :
    diagRead (X 0 * mono 0 i 0 0 * (term H (j+1))^2) = 0 := by
  let Y : Poly a b := mono 0 i 0 0
  let K' := term H (j+1)
  have hK : K' ∈ span a b (bounds a b (j+1)) := (EvenGrid.Inject.Division.line H (j+1)).property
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
  exact interpolate_diag (EvenGrid.Inject.Division.line H (j+1)).property (diagonal_samples v.diagonal_moment)

end
end Harborth.EvenGrid.Inject.Division
end

/-! ### EndDivisionPatch -/
section
namespace Harborth.EvenGrid.Inject.Division
open MvPolynomial Finset
open Harborth.Common (B1 K A s u weight velocity)
open Harborth.Common.Ordered (weight_nonzero s_injective u_injective)
noncomputable section
variable {a b i j : ℕ} {G : B1 a b} {T : Tail a b} {J f g : Poly a b}
set_option maxHeartbeats 750000
variable {H : Ready G T J}

theorem py_xi (k : ℕ) (f : Poly a b) : py k (xi * f) = xi * py k f := by
  induction f using by_mono with
  | h =>
    rw [show (xi : Poly a b) = mono 1 0 0 0 + mono 0 0 1 0 by simp [xi,mono]]
    simp only [add_mul,mono_mul,py,map_add,onMono_apply,zero_add]
  | z => simp
  | add _ _ i j => rw [mul_add,map_add,i,j,map_add,mul_add]
  | scale _ _ i => rw [mul_smul_comm,map_smul,i,map_smul,mul_smul_comm]

theorem py_rho (k : ℕ) (f : Poly a b) : py k (rho f) = rho (py k f) := by
  induction f using by_mono with
  | h => simp only [rho_mono,py,onMono_apply]
  | z => simp
  | add _ _ i j => simp only [map_add,i,j]
  | scale _ _ i => simp only [map_smul,i]

theorem py_y (k : ℕ) (f : Poly a b) : py k (X 1 * f) = py k (X 3 * f) := by
  have h := py_eta k f
  rw [eta,add_mul,map_add,CharTwo.add_eq_zero] at h
  exact h

theorem py_rev_y (k : ℕ) (f : Poly a b) :
    py k (X 1 * rev f) = rho (py k (X 1 * f)) := by
  rw [py_y,show X 3 * rev f = rev (X 1 * f) by simp [rev,flip],
    ← py_base k (rev _),py_rev,py_rho,py_base]

def totalY (T : Tail a b) (i : ℕ) := X 3 * shift T i
def totalD (T : Tail a b) (i : ℕ) := X 3 * coeffs T i

theorem totalY_step (H : Regular G T) (k i : ℕ) :
    py k (totalY T i) = py k (totalD T i) + xi * py k (totalY T (i+1)) := by
  rw [← py_xi,← map_add]
  apply CharTwo.add_eq_zero.mp
  rw [← map_add]
  have e : totalY T i + (totalD T i + xi * totalY T (i+1)) =
      eta * (X 2 * X 3 * next T i) := by
    unfold totalY totalD
    rw [step H i,shift_next H]
    unfold xi theta v eta
    ring_nf
    simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]
  rw [e,py_eta]

def alt (f : Poly a b) := f + rho f
def patch (H : Ready G T J) (i : ℕ) :=
  py b (X 1 * term H i) + alt (py b (totalY T i))

theorem patch_zero (H : Ready G T J) : patch H 0 = py b (X 3 * center T J) := by
  have m : py b (X 1 * py 0 J) = py b (X 1 * J) := by
    obtain ⟨q,hq⟩ := py_dvd J
    apply CharTwo.add_eq_zero.mp
    rw [add_comm,← map_add,← mul_add,hq,mul_left_comm,py_eta]
  rw [patch,term_zero,m,totalY,shift_zero,← py_y,center,← py_y b (J + _),
    mul_add,mul_add,map_add,map_add,py_rev_y,alt]

theorem patch_step (v : Valid H i) :
    xi * patch H (i+1) = patch H i + alt (py b (totalD T i)) := by
  unfold patch alt
  rw [v.eq,mul_left_comm (X 1),py_xi,totalY_step H.toRegular b i,map_add,map_mul rho,rho_xi]
  ring_nf
  simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]

def outer (a b : ℕ) : Pred := fun x y s t => x<a ∧ s<a ∧ y<b ∧ t≤b
def inner (a b : ℕ) : Pred := fun x y s t => x+1<a ∧ s+1<a ∧ y<b ∧ t≤b

lemma outer_split (h : f ∈ span a b (outer a b)) : py b f ∈ span a b (outer a b) := by
  apply span_map _ h
  intro x y s t p
  rw [py,onMono_apply]
  apply mono_mem; unfold outer at *; omega

lemma outer_t (h : f ∈ central a b) : X 3 * f ∈ span a b (outer a b) := by
  rw [show (X 3 : Poly a b) = mono 0 0 0 1 by simp [mono]]
  exact shift_mem h (by unfold outer; intros; omega)

lemma coeff_central (H : Regular G T) (i : ℕ) : coeffs T i ∈ central a b :=
  span_mono (by intros; omega) (coeffs_mem H i)

lemma d_outer (H : Regular G T) (i : ℕ) :
    py b (totalD T i) ∈ span a b (outer a b) :=
  outer_split (outer_t (coeff_central H i))

theorem outer_alt (h : f ∈ span a b (outer a b)) : alt f ∈ span a b (outer a b) := by
  refine Submodule.add_mem _ h ?_
  apply span_map rho.toLinearMap h
  intro x y s t k
  change rho (mono x y s t) ∈ _
  rw [rho_mono]
  exact mono_mem ⟨k.2.1,k.1,k.2.2⟩

theorem inner_div (h : xi * f ∈ span a b (outer a b)) : f ∈ span a b (inner a b) := by
  apply span_iff.mpr
  intro m hm
  have nz : f ≠ 0 := by rintro rfl; simp at hm
  have nx : (xi : Poly a b) ≠ 0 := left_ne_zero_of_mul wz_ne
  have k (i : Fin 4) (r : ℕ) (u : ∀ n : Fin 4 →₀ ℕ, outer a b (n 0) (n 1) (n 2) (n 3) →
      n i ≤ r) : degreeOf i (xi : Poly a b) + m i ≤ r := by
    refine le_trans (Nat.add_le_add_left
      (degreeOf_le_iff.mp (le_refl (degreeOf i f)) m hm) _) ?_
    rw [← degreeOf_mul_eq nx nz]
    exact degreeOf_le_iff.mpr fun n hn => u n (span_iff.mp h n hn)

  obtain ⟨n,hn⟩ := support_nonempty.mpr (mul_ne_zero nx nz)
  have z := span_iff.mp h n hn
  unfold outer at z
  have dx := k 0 (a-1) (fun _ p => Nat.le_sub_one_of_lt p.1)
  have ds := k 2 (a-1) (fun _ p => Nat.le_sub_one_of_lt p.2.1)
  have dy := k 1 (b-1) (fun _ p => Nat.le_sub_one_of_lt p.2.2.1)
  have dt := k 3 b (fun _ p => p.2.2.2)
  have one (i j : Fin 4) (hij : i ≠ j) :
      degreeOf i (X i + X j : Poly a b) = 1 := by
    have lt : degreeOf i (X j : Poly a b) < degreeOf i (X i : Poly a b) := by
      rw [degreeOf_X_of_ne hij,degreeOf_X_self]; decide
    rw [degreeOf_add_eq_of_degreeOf_lt lt,degreeOf_X_self]
  rw [xi,one 0 2 (by decide)] at dx
  rw [xi,add_comm (X 0),one 2 0 (by decide)] at ds

  unfold inner; omega

theorem patch_mem (v : ∀ r < i, Valid H r) : patch H i ∈ span a b (outer a b) := by
  induction i with
  | zero => rw [patch_zero]; exact outer_split (outer_t H.cen)
  | succ i ih =>
    refine span_mono (P:=inner a b) (by unfold inner outer; intros; omega) (inner_div ?_)
    rw [patch_step (v i (by omega))]
    exact Submodule.add_mem _ (ih (fun r hr => v r (by omega))) (outer_alt (d_outer H.toRegular i))

end
end Harborth.EvenGrid.Inject.Division
end

/-! ### EndDivisionHalf -/
section
namespace Harborth.EvenGrid.Inject.Division
open MvPolynomial Finset
open Harborth.Common (B1 K A s u weight velocity)
open Harborth.Common.Ordered (weight_nonzero s_injective u_injective)
noncomputable section
variable {a b i j : ℕ} {G : B1 a b} {T : Tail a b} {J f g : Poly a b}
set_option maxHeartbeats 750000
variable {H : Ready G T J}

theorem py_bar (k : ℕ) (f : Poly a b) : py 0 (py k f) = py 0 f := by
  induction f using by_mono with
  | h x y s t =>
    simp only [py,onMono_apply]
    rw [show y+t-k+min (y+t) k=y+t by omega]
  | z => simp
  | add _ _ i j => simp only [map_add,i,j]
  | scale _ _ i => simp only [map_smul,i]

theorem lower_alt (f : Poly a b) : alt (lower (alt f)) = alt f := by
  have h : equal (rho f) = equal f := by
    induction f using by_mono with
    | h x y s t =>
      rw [rho_mono,equal,onMono_apply,onMono_apply]
      by_cases k : x=s
      · simp [k]
      · simp [k,Ne.symm k]
    | z => simp
    | add _ _ i j => simp only [map_add,i,j]
    | scale _ _ i => simp only [map_smul,i]
  have k : rho (alt f) = alt f := by rw [alt,map_add,rho_rho,add_comm]
  have z : equal (alt f) = 0 := by rw [alt,map_add,h,CharTwo.add_self_eq_zero]
  have q := split_polynomial (alt f)
  rw [k,z,add_zero] at q
  exact q.symm

def wing (H : Ready G T J) (j : ℕ) :=
  mono 0 1 1 0 * term H (j+1)

theorem wing_alt (hs : rho (term H i) = term H i) (hd : px 0 (term H i) = 0) :
    alt (wing H i) = X 1 * term H i := by
  have e := term_succ H i
  rw [hd,add_zero] at e
  have k : rho (term H (i+1)) = term H (i+1) := by
    apply mul_left_cancel₀ (show (xi : Poly a b) ≠ 0 from left_ne_zero_of_mul wz_ne)
    rw [← rho_xi,← map_mul,rho_xi,← e,hs]
  rw [alt,wing,map_mul,rho_mono,k,e]
  simp [mono,xi]; ring

theorem patch_alt (hs : rho (term H i) = term H i) (hd : px 0 (term H i) = 0) :
    alt (lower (patch H i)) = patch H i := by
  have k : patch H i = alt (py b (wing H i + totalY T i)) := by
    rw [patch,← wing_alt hs hd]
    simp only [alt,map_add,py_rho]
    ac_rfl
  rw [k,lower_alt]

theorem col_read (v : Valid H i)
    (hf : f ∈ span a b (outer a b)) :
    col G (term H i * f) = M G (shift T i * alt f) := by
  unfold alt
  induction hf using Submodule.span_induction with
  | mem f m =>
    obtain ⟨x,y,s,t,k,rfl⟩ := m
    rw [v.tests s k.2.1 x k.1 t k.2.2.2 y k.2.2.1,rho_mono,add_comm (mono _ _ _ _),mul_comm]
  | zero => simp
  | add f g _ _ h k =>
    rw [mul_add,map_add,h,k,map_add rho,add_add_add_comm f g,← map_add,← mul_add]
  | smul c f _ h => rw [mul_smul_comm,map_smul,h,map_smul,← smul_add,mul_smul_comm,map_smul]

theorem wing_eq (v : Valid H i) (hd : px 0 (term H (i+1)) = 0) :
    col G (mono 0 1 1 0 * (term H (i+1))^2) =
      col G (term H i * wing H (i+1)) := by
  have e := term_succ H (i+1)
  rw [hd,add_zero] at e
  rw [v.eq,wing,e]
  congr 1
  ring

theorem completion (h : ∀ r ≤ j, Valid H r) (hd : px 0 (term H (j+1)) = 0) :
    col G (mono 0 1 1 0 * (term H (j+1))^2) =
      col G (term H j * totalY T (j+1)) + M G (shift T j * patch H (j+1)) := by
  have v := h j le_rfl
  have k := patch_alt v.next_symm hd
  have m := lower_mem (patch_mem (H:=H) (i:=j+1) (fun r hr => h r (by omega)))
  let f := wing H (j+1) + (totalY T (j+1) + lower (patch H (j+1)))
  have bnd : py 0 f ∈ span a b (under a) := by
    have yh : totalY T (j+1) ∈ span a b (fun x _ s _ => x+s+1 < 2*a) := by
      rw [totalY,show (X 3 : Poly a b) = mono 0 0 0 1 by simp [mono]]
      exact shift_mem (shift_bound H.toRegular _) (by rintro x y s t ⟨d,k⟩;omega)
    have g : f ∈ span a b (fun x _ s _ => x+s+1 < 2*a) := by
      refine Submodule.add_mem _ (shift_mem (EvenGrid.Inject.Division.line H (j+1+1)).property ?_)
        (Submodule.add_mem _ yh (span_mono ?_ m))
      · unfold bounds; intros; omega
      · unfold outer; intros; omega
    apply span_map _ g
    intro x y s t p
    rw [py,onMono_apply]
    apply mono_mem; unfold under; omega
  have sym : rho (py 0 f) = py 0 f := by
    apply CharTwo.add_eq_zero.mp
    rw [← py_rho,← map_add,add_comm]
    have e : alt f = X 1 * term H (j+1) + (alt (totalY T (j+1)) + patch H (j+1)) := by
      rw [← wing_alt v.next_symm hd,← k]
      unfold f alt
      simp only [map_add]
      ac_rfl
    change py 0 (alt f) = 0
    rw [e,patch]
    simp only [alt,map_add,← py_rho,py_bar]
    rw [← add_assoc,CharTwo.add_self_eq_zero]
  have z := v.symmetric_vanish bnd sym
  rw [mul_comm,col_py,mul_comm] at z
  unfold f at z
  rw [mul_add,mul_add,map_add,map_add,col_read v m,k] at z
  rw [wing_eq v hd]
  exact CharTwo.add_eq_zero.mp z

end
end Harborth.EvenGrid.Inject.Division
end

/-! ### EndDivisionRead -/
section
namespace Harborth.EvenGrid.Inject.Division
open MvPolynomial Finset
open Harborth.Common (B1 K A s u weight velocity)
open Harborth.Common.Ordered (weight_nonzero s_injective u_injective)
noncomputable section
variable {a b i j : ℕ} {G : B1 a b} {T : Tail a b} {J f g : Poly a b}
set_option maxHeartbeats 750000
variable {H : Ready G T J}

lemma read_split (H : Regular G T) (r : ℕ) (hf : f ∈ span a b (outer a b))
    (hg : g ∈ central a b) (he : py 0 f = py 0 (X 3 * g)) :
    M G (xi * shift T r * f) = test G T r g := by
  have d : eta ∣ f + X 3 * g := by
    have e := dvd_add (py_dvd f) (py_dvd (X 3 * g))
    rwa [he,add_add_add_comm,CharTwo.add_self_eq_zero,add_zero] at e
  have h := split_free H r (Submodule.add_mem _ hf (outer_t hg)) d
  rw [mul_add,map_add,CharTwo.add_eq_zero] at h
  rw [h,test]
  exact congrArg (M G) (by ac_rfl)

def coeffTest (G : B1 a b) (T : Tail a b) (r i : ℕ) :=
  test G T r (coeffs T i + rev (coeffs T i))

lemma read_alt (H : Regular G T) (r i : ℕ) (hf : f ∈ span a b (outer a b))
    (he : py 0 f = py 0 (totalD T i)) :
    M G (xi * shift T r * alt f) = coeffTest G T r i := by
  have k := coeff_central H i
  unfold coeffTest
  refine read_split H r (outer_alt hf) (Submodule.add_mem _ k (span_rev k (by intros;omega))) ?_
  rw [alt,map_add,py_rho,he,totalD,mul_add,map_add,← py_y _ (rev _),py_rev_y,py_y _ (coeffs _ _)]

lemma patch_move (h : ∀ k < i, Valid H k)
    (hs : rho (term H i) = term H i) (hd : px 0 (term H i) = 0) (r : ℕ) :
    M G (shift T r * patch H i) = M G (xi * shift T (r+1) * patch H i) := by
  have k := move H.toRegular r _ (lower_mem (patch_mem (H:=H) (i:=i) h))
  rw [← alt,patch_alt hs hd] at k
  exact k

lemma column_step (v : Valid H i) (k : ℕ) :
    col G (term H i * totalY T k) =
      col G (term H i * (xi * totalY T (k+1))) + coeffTest G T (i+1) k := by
  have m : totalD T k ∈ span a b (outer a b) := outer_t (coeff_central H.toRegular k)
  rw [mul_comm,← col_py G (totalY T k),totalY_step H.toRegular 0,← py_xi,add_mul,map_add,
    col_py,col_py,mul_comm (totalD T _),col_read v m,add_comm,mul_comm (xi * _)]
  have l := move H.toRegular i _ m
  rw [← alt] at l
  rw [l,read_alt H.toRegular _ _ m rfl]

end
end Harborth.EvenGrid.Inject.Division
end

/-! ### EndDivision -/
section
namespace Harborth.EvenGrid.Inject.Division
open MvPolynomial Finset
open Harborth.Common (B1 K A s u weight velocity)
open Harborth.Common.Ordered (weight_nonzero s_injective u_injective)
noncomputable section
variable {a b i j : ℕ} {G : B1 a b} {T : Tail a b} {J f g : Poly a b}
set_option maxHeartbeats 750000
variable {H : Ready G T J}

lemma patch_series (h : ∀ k < i, Valid H k)
    (hs : rho (term H i) = term H i) (hd : px 0 (term H i) = 0) (r : ℕ) :
    M G (shift T r * patch H i) =
      test G T (r+i+1) (center T J) +
      ∑ l ∈ range i, coeffTest G T (r+1+l+1) (i-(l+1)) := by
  induction i generalizing r with
  | zero =>
    rw [patch_move h hs hd,patch_zero,sum_range_zero,add_zero,Nat.add_zero]
    exact read_split H.toRegular _ (outer_split (outer_t H.cen)) H.cen (py_bar _ _)
  | succ i ih =>
    have v := h i (by omega)
    have q := move H.toRegular (r+1) _ (d_outer H.toRegular i)
    rw [← alt] at q
    rw [patch_move h hs hd,mul_comm xi,mul_assoc,patch_step v,mul_add,map_add,
      q,read_alt H.toRegular _ i (d_outer H.toRegular _) (py_bar _ _),
      ih (fun k hk => h k (by omega)) v.symm v.diag (r+1),sum_range_succ',
      Nat.add_zero,Nat.add_sub_cancel,show r+1+i=r+(i+1) by omega,add_assoc]
    refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) ?_ rfl)
    refine sum_congr rfl fun l _ => ?_
    rw [show r+1+1+l = r+1+(l+1) by omega,show i+1-(l+1+1)=i-(l+1) by omega]

theorem column_series (h : ∀ r ≤ j, Valid H r) (k : ℕ) :
    col G (term H j * totalY T k) =
      col G (J * (xi * totalY T (k+(j+1)))) +
        ∑ r ∈ range (j+1), coeffTest G T (r+1) (k+(j+1)-(r+1)) := by
  induction j generalizing k with
  | zero =>
    rw [column_step (h 0 le_rfl),term_zero,col_py,sum_range_one,Nat.add_sub_cancel]
  | succ j ih =>
    have v := h j (by omega)
    rw [column_step (h _ le_rfl),← mul_assoc,mul_comm (term H _),← v.eq,
      ih (fun r hr => h r (by omega)) (k+1),sum_range_succ _ (j+1),add_assoc (col G _),
      show k+1+(j+1)=k+(j+1+1) by omega,Nat.add_sub_cancel]

theorem expansion (H : Ready G T J) : Expansion H := by
  intro j h hd
  change col G (mono 0 1 1 0 * (term H (j+1))^2) =
    col G (J * (xi * X 3 * shift T (2*(j+1)))) + test G T (2*(j+1)) (center T J) +
    ∑ r ∈ range (2*(j+1)), coeffTest G T (r+1) (2*(j+1)-(r+1))
  rw [completion h hd,column_series h,patch_series (fun r hr => h r (by omega))
    (h j le_rfl).next_symm hd,two_mul,sum_range_add _ (j+1) (j+1),
    show j+(j+1)+1=j+1+(j+1) by omega,totalY,← mul_assoc xi,add_add_add_comm]
  refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) rfl ?_)
  refine sum_congr rfl fun r _ => ?_
  rw [show j+1+(j+1)-(j+1+r+1)=j+1-(r+1) by omega]

end
end Harborth.EvenGrid.Inject.Division
end

/-! ### Derivative -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common Finset MvPolynomial
open Harborth.Common.Ordered (Acts differentiate diffTerm paired binary_square square_inj)
noncomputable section
variable {a b e g h y : ℕ} {G : B1 a b} {δ : K a b →+ K a b}
set_option maxHeartbeats 1200000

theorem derive_mask (act : Acts δ h y e g) (p r : A a) (q t : A b)
    (x z : K a b) (hz : z^2 = z) :
    δ (weight s p * weight u q * (weight s r * weight u t) * z *
      ((s p + s r) * u t * x^2)) =
      (weight s p * weight u q * (weight s r * weight u t) * z *
        ((s p^e * u q^y * s r^g * u t^h + s p^g * u q^y * s r^e * u t^h) * x))^2 := by
  have k := congrArg₂ (· + ·) (act p r t q (z*x)) (act r p t q (z*x))
  rw [←map_add,←CharTwo.add_sq] at k
  refine Eq.trans (congrArg δ ?_) (k.trans (congrArg (· ^ 2) ?_))
  · unfold diffTerm; rw [mul_pow,hz];ring
  unfold paired;ring

theorem derive_M (act : Acts δ h y e g) (G : B1 a b) (f : Poly a b) :
    δ (M G (xi * X 3 * f^2)) =
      (M G ((mono e y g h + mono g y e h) * f))^2 := by
  change δ (Positive.M G (tab _)) = (Positive.M G (tab _))^2
  simp only [Positive.M,LinearMap.coe_mk,AddHom.coe_mk,map_sum,CharTwo.sum_sq]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ =>
    sum_congr rfl fun r _ => sum_congr rfl fun t _ => ?_
  simp [tab_apply,xi,mono,Positive.w]
  apply derive_mask act
  simp only [Positive.bit,CharTwo.add_sq,binary_square]

theorem derive_col (act : Acts δ h y e g) (G : B1 a b) (f : Poly a b) :
    δ (col G (mono 0 1 1 0 * f^2)) = (col G (f * mono g y e h))^2 := by
  simp only [col_apply,mul_sum,map_sum,CharTwo.sum_sq]
  refine sum_congr rfl fun i _ => sum_congr rfl fun p _ => sum_congr rfl fun r _ => ?_
  let z := Path.entry (k:=K a b) G p i r i
  have hz : z^2=z := binary_square _
  refine Eq.trans (congrArg δ ?_) ((act r p i i (z * tab f i p i r)).trans (congrArg (· ^ 2) ?_))
  · unfold diffTerm
    rw [mul_pow,hz]
    simp [z,tab_apply,mono];ring
  unfold paired
  simp [z,tab_apply,mono];ring

theorem derivative {f : Poly a b} (hs : M G (xi * X 3 * f^2) = 0) :
    ∀ e ≤ a, ∀ g < a, ∀ h ≤ b, ∀ y < b, M G ((mono e y g h + mono g y e h) * f) = 0 := by
  intro e he g hg h hh y hy
  obtain ⟨δ,act⟩ := differentiate hh hy he hg
  apply sq_eq_zero_iff.mp
  rw [←derive_M act,hs,map_zero]

theorem derivative_eq {f g : Poly a b}
    (hs : col G (mono 0 1 1 0 * f^2) = M G (xi * X 3 * g^2)) :
    ∀ e ≤ a, ∀ k < a, ∀ h ≤ b, ∀ y < b,
      col G (f * mono k y e h) = M G ((mono e y k h + mono k y e h) * g) := by
  intro e he k hg h hh y hy
  obtain ⟨δ,act⟩ := differentiate hh hy he hg
  apply square_inj
  rw [←derive_col act,←derive_M act,hs]

end
end Harborth.EvenGrid.Inject
end

/-! ### DerivativeDiag -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common Finset MvPolynomial
open Harborth.Common.Ordered (Acts differentiate diffTerm paired binary_square square_inj)
noncomputable section
variable {a b e g h y : ℕ} {G : B1 a b} {δ : K a b →+ K a b}
set_option maxHeartbeats 1200000

theorem derive_full_mask (act : Acts δ h y e g) (p r : A a) (q t : A b)
    (x z : K a b) (hz : z^2 = z) :
    δ (weight s p * weight u q * (weight s r * weight u t) * z *
      ((s p + s r) * (u q + u t) * x^2)) =
      (weight s p * weight u q * (weight s r * weight u t) * z *
        ((s p^e * s r^g + s p^g * s r^e) * (u q^h * u t^y + u q^y * u t^h) * x))^2 := by
  have k := congrArg₂ (· + ·) (derive_mask act p r q t x z hz) (derive_mask act p r t q x z hz)
  rw [←map_add,←CharTwo.add_sq] at k
  refine Eq.trans (congrArg δ ?_) (k.trans (congrArg (· ^ 2) ?_)) <;> ring

theorem derive_wz (act : Acts δ h y e g) (G : B1 a b) (f : Poly a b) :
    δ (M G (wz * f^2)) =
      (M G (((mono e 0 g 0 + mono g 0 e 0) * (mono 0 h 0 y + mono 0 y 0 h)) * f))^2 := by
  change δ (Positive.M G (tab _)) = (Positive.M G (tab _))^2
  simp only [Positive.M,LinearMap.coe_mk,AddHom.coe_mk,map_sum,CharTwo.sum_sq]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ =>
    sum_congr rfl fun r _ => sum_congr rfl fun t _ => ?_
  simp [tab_apply,wz,mono,Positive.w]
  apply derive_full_mask act
  simp only [Positive.bit,CharTwo.add_sq,binary_square]

theorem derivative_diag {f : Poly a b}
    (hs : ∑ p, ∑ q, weight s p ^ 2 * weight u q ^ 2 * s p * u q * (tab f q p q p)^2 =
      M G (wz * f^2)) :
    ∀ e ≤ a, ∀ g < a, ∀ h ≤ b, ∀ y < b,
    ∑ p, ∑ q, weight s p ^ 2 * weight u q ^ 2 * s p ^ (e+g) * u q ^ (h+y) * tab f q p q p =
      M G (((mono e 0 g 0 + mono g 0 e 0) * (mono 0 h 0 y + mono 0 y 0 h)) * f) := by
  intro e he g hg h hh y hy
  obtain ⟨δ,act⟩ := differentiate hh hy he hg
  apply square_inj
  rw [←derive_wz act,←hs]
  simp only [CharTwo.sum_sq,map_sum]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  symm
  refine Eq.trans (congrArg δ ?_) ((act p p q q (tab f q p q p)).trans (congrArg (· ^ 2) ?_))
  · unfold diffTerm; ring
  unfold paired; rw [pow_add,pow_add];ring

end
end Harborth.EvenGrid.Inject
end

/-! ### HalfCalc -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common (B1 K A s u)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ} {G : B1 a b} {J N : Poly a b}
set_option maxHeartbeats 700000

theorem half_calc (_ha : 2 ≤ a) (_hb : 2 ≤ b) {G : B1 a b} {J N : Poly a b}
    (alt : diag J = 0) (van : Vanish G J)
    (hJ : J ∈ span a b (fun x _ s _ => x+s+2 ≤ 2*a))
    (decomp : J = N + rev N)
    (hN : N ∈ span a b (fun x _ s _ => x+s+2 ≤ 2*a))
    (caps : xi * X 1 * J * N ∈ four a b (4*a-2) (4*b-2) (2*(a+b)-2) (2*(a+b)-2))
    (orth : M G (wz * J * N) = 0) :
    ∀ e ≤ a, ∀ g < a, ∀ h ≤ b, ∀ y < b,
      col G (J * mono g y e h) = M G ((mono e y g h + mono g y e h) * J) := by
  have small : X 0 * X 3 * J * N ∈ span a b (fun x _ s _ => x+s+2 < 4*a) := by
    have t : (X 0 * X 3 : Poly a b) ∈ span a b (fun x _ s _ => x+s = 1) := by
      simpa [mono] using (mono_mem (a:=a) (b:=b) (P:=fun x _ s _ => x+s = 1)
        (x:=1) (y:=0) (s:=0) (t:=1) rfl)
    have tj : X 0 * X 3 * J ∈ span a b (fun x _ s _ => x+s+1 ≤ 2*a) :=
      span_mul t hJ (by intros; omega)
    exact span_mul tj hN (by intros; omega)
  have z : diag (X 0 * X 3 * J * N) = 0 := by
    unfold diag at alt ⊢
    rw [map_mul,map_mul,alt,mul_zero,zero_mul]
  rw [mul_add 2 a b] at caps
  exact derivative_eq ((half_col van decomp (Division.col_rev G small z).symm).trans
    (half_mask decomp orth (mask_all G caps)))

end
end Harborth.EvenGrid.Inject
end

/-! ### StartId -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common (B1 K A s u)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ} {G : B1 a b} {D : Poly a b} {U V T : Tail a b}
set_option maxHeartbeats 700000

theorem col_switch (G : B1 a b) (f : Poly a b) (e y g h : ℕ) :
    col G (mono e y g h * f) = col G (mono e h g y * f) := by
  simp only [col_apply]
  refine sum_congr rfl fun i _ => congrArg (_ * ·)
    (sum_congr rfl fun p _ => sum_congr rfl fun r _ => ?_)
  simp only [tab_apply,map_mul,mono,map_pow,aeval_X]
  change _ * (s p ^ e * u i ^ y * s r ^ g * u i ^ h * _) =
    _ * (s p ^ e * u i ^ h * s r ^ g * u i ^ y * _)
  ring

theorem start_id (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hd : D ∈ four a b (2*a-1) (2*b-1) (a+b-2) (a+b-1)) (hv : Vanish G D)
    (diagD : diag D = 0) (reg : Regular G V) (ht : T.r 0 = U.r 0 + V.r 0)
    (h1 : ∀ e < a, ∀ g < a, ∀ h ≤ b, ∀ y < b,
      M G ((mono e y g h + mono g y e h) * D) = M G ((mono e y g h + mono g y e h) * U.r 0))
    (h2 : ∀ e < a, ∀ g < a, ∀ h ≤ b, ∀ y < b,
      M G ((mono e h g y + mono g h e y) * rev D) = M G ((mono e h g y + mono g h e y) * V.r 0)) : Start G T (D + rev D) := by
  intro e he g hg h hh y hy
  let δ : Poly a b := mono e y g h + mono g y e h
  have div : xi ∣ δ := start_delta_factor _ _ _ _
  have sym := Division.col_rev G (f := mono e y g h * D) (shift_mem hd (by intros;omega))
    (by rw [diag,map_mul,← diag,← diag,diagD,mul_zero])
  rw [rev,map_mul,← rev,rev_mono,← rev,col_switch G _ g h e y] at sym
  have applyR : R G (δ * D) = col G (δ * D) := by
    obtain ⟨q,hq⟩ := div
    rw [hq]
    exact R_col G hv q
  have high : δ * D ∈ four a b (4*a-2) (4*b-2) (2*a+2*b-2) (2*a+2*b-2) := by
    unfold δ
    rw [add_mul]
    exact Submodule.add_mem _ (shift_mem hd (by intros;omega)) (shift_mem hd (by intros;omega))
  have t := mask_all G high
  have vr : rev (δ * D) = (mono e h g y + mono g h e y) * rev D := by
    unfold δ
    rw [rev,map_mul,map_add,← rev,rev_mono,← rev,rev_mono,add_comm]
    rfl
  rw [vr] at t
  calc
    _ = col G (δ * D) := by
      unfold δ
      rw [add_mul,add_mul,map_add,map_add,mul_comm D,mul_comm (rev D),sym,add_comm]
    _ = _ := by
      rw [← applyR,t,ht,mul_add,map_add,h2 e he g hg h hh y hy,start_exchange reg he hg hy hh]
      exact congrArg (· + _) (h1 e he g hg h hh y hy)

end
end Harborth.EvenGrid.Inject
end
