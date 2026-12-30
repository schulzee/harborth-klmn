import Mathlib.Combinatorics.Nullstellensatz
import Harborth.EvenGrid.Inject

/-!
# Injectivity for an even grid: Division
Paper: Section `sec:even`, Proposition `prop:inj`.
Parts: StartEdgeBase, StartEdge, StartIdMove, MaskCol, MaskRule, MaskCentral, InjectAPI,
DescentDiag, DescentHalf, SymCap, HalfOrth, HalfCalcAlgebra, DivisionDefs, .... Last result: `mask`.
-/

/-! ### StartEdgeBase -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common
open Harborth.Common.Ordered (mon_mem spanOf)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ} {G : B1 a b} {D : Poly a b} {U V : Tail a b}
set_option maxHeartbeats 250000

def weakA (G : B1 a b) :=
  Grid.ASpace a b ⊓ Grid.perp (Grid.form G) (Grid.coreSpace a b ⊔ Grid.ASpace a b)

def edgeSpace (G : B1 a b) :=
  span a b (fun _ _ s t => s<a ∧ t+1<b) ⊔ Submodule.comap tab.toLinearMap (weakA G)

private theorem weak_zero {P : Poly a b} (hp : tab P ∈ weakA G)
    {x y s t : ℕ} (hx : x<a) (hy : y<b) (hs : s+1<a) (ht : t<b) :
    M G (wz * P * mono x y s t) = 0 := by
  have hL : Ordered.rev (tab (mono x y s t : Poly a b)) ∈ Grid.coreSpace a b ⊔ Grid.ASpace a b := by
    rw [← tab_rev,rev_mono,tab_mono]
    by_cases h : y+1=b
    · apply Submodule.mem_sup_right
      apply mon_mem
      simp only [Grid.fringeA]; omega
    · apply Submodule.mem_sup_left
      apply mon_mem
      simp only [Grid.core]; omega
  have f := hp.2 _ hL
  rw [← Positive.via] at f
  change Positive.M G (tab _) = _
  rw [map_mul tab,map_mul tab,tab_wz]
  exact f

theorem edge_wz (h : D ∈ edgeSpace G) {x y s t : ℕ}
    (hx : x<a) (hy : y<b) (hs : s+1<a) (ht : t<b) :
    M G (wz * D * mono x y s t) = 0 := by
  obtain ⟨P,hP,Q,hQ,rfl⟩ := Submodule.mem_sup.mp h
  rw [mul_add,add_mul,map_add,weak_zero (P:=Q) (G:=G) hQ hx hy hs ht,add_zero]
  have hw : (wz : Poly a b) ∈ span a b (fun _ _ s t => s≤1 ∧ t≤1) := by
    rw [show (wz : Poly a b) = mono 1 1 0 0 + mono 1 0 0 1 + mono 0 1 1 0 + mono 0 0 1 1 by
      simp [wz,mono]; ring]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_) ?_ <;> exact mono_mem (by decide)
  apply free_target
  have hwp : wz * P ∈ span a b (fun _ _ s t => s≤a ∧ t<b) :=
    span_mul hw hP (by intros;omega)
  rw [mul_comm (wz * P) (mono x y s t)]
  exact span_mul (mono_mem (x:=x) (y:=y) (s:=s) (t:=t) (P := fun _ _ u v => u+1<a ∧ v<b) ⟨hs,ht⟩) hwp (by intros;omega)

theorem edge_zero (h : D + U.r 0 ∈ edgeSpace G) (reg : Regular G U)
    {x y s t : ℕ} (hx : x<a) (hy : y<b) (hs : s+1<a) (ht : t<b) :
    M G (wz * D * mono x y s t) = 0 := by
  have r := edge_wz h hx hy hs ht
  have z := reg.van 0 (mono x y s t) (mono_mem (by unfold tbox;omega))
  rw [mul_add,add_mul,map_add,z,add_zero] at r
  exact r

end
end Harborth.EvenGrid.Inject
end

/-! ### StartEdge -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common
open Harborth.Common.Ordered (mon_mem spanOf)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ} {G : B1 a b} {D : Poly a b} {U V : Tail a b}
set_option maxHeartbeats 320000

theorem edge_free (h : D ∈ edgeSpace G) {s t : ℕ} (hs : s<a) (ht : t<b) (x y : ℕ) :
    M G (mono x y s t * D) = 0 := by
  obtain ⟨P,hP,Q,hQ,rfl⟩ := Submodule.mem_sup.mp h
  rw [mul_add,map_add]
  have f : M G (mono x y s t * P) = 0 := by
    apply free_target
    exact span_mul (mono_mem (x:=x) (y:=y) (s:=s) (t:=t) (P:=fun _ _ u v => u<a ∧ v<b) ⟨hs,ht⟩) hP (by intros;omega)
  rw [f,zero_add]
  change Positive.M G (tab _) = _
  rw [map_mul tab,tab_mono]
  have q : tab Q ∈ weakA G := hQ
  refine Positive.product_free _ (mon_mem ⟨y,x,t,s⟩ (P:=fun f => f.y<a ∧ f.v<b) ⟨hs,ht⟩)
    (show tab Q ∈ Grid.ASpace a b from q.1) ?_
  simp only [Path.short,Grid.fringeA]; intros;omega

theorem edge_step (h : D ∈ edgeSpace G) {x y s t : ℕ}
    (hx : x+1<a) (hy : y<b) (hs : s+1<a) (ht : t≤b) :
    M G (mono (x+1) y s t * D) = M G (mono x y (s+1) t * D) := by
  by_cases z : t<b
  · rw [edge_free h (by omega) z,edge_free h hs z]
  obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show t ≠ 0 by omega)
  have h' := edge_wz h (by omega : x<a) hy hs (by omega : q<b)
  rw [show wz * D * mono x y s q =
      (mono (x+1) y s (q+1) * D + mono x y (s+1) (q+1) * D) +
      (mono (x+1) (y+1) s q * D + mono x (y+1) (s+1) q * D) by
        simp only [mono,wz,pow_succ];ring,
    map_add,map_add,map_add,edge_free h (by omega : s<a) (by omega : q<b),
    edge_free h hs (by omega : q<b),add_zero,add_zero] at h'
  exact CharTwo.add_eq_zero.mp h'

theorem edge_move (h : D ∈ edgeSpace G) {y t : ℕ} (hy : y<b) (ht : t≤b)
    (x s n : ℕ) (hx : x+n<a) (hs : s+n<a) :
    M G (mono (x+n) y s t * D) = M G (mono x y (s+n) t * D) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc,edge_step (x:=x+n) h hx hy (show s+1<a by omega) ht,
      ih (s+1) (by omega) (by omega),show s+1+n = s+n.succ by omega]

theorem edge_left (h : D + U.r 0 ∈ edgeSpace G) :
    ∀ e < a, ∀ g < a, ∀ h ≤ b, ∀ y < b,
    M G ((mono e y g h + mono g y e h) * D) = M G ((mono e y g h + mono g y e h) * U.r 0) := by
  intro e he g hg t ht y hy
  apply CharTwo.add_eq_zero.mp
  rw [← map_add,← mul_add,add_mul,map_add,CharTwo.add_eq_zero]
  rcases le_total g e with l|l
  · simpa [Nat.add_sub_of_le l] using edge_move h hy ht g g (e-g) (by omega) (by omega)
  · symm
    simpa [Nat.add_sub_of_le l] using edge_move h hy ht e e (g-e) (by omega) (by omega)

theorem edge_right (G : B1 a b) {D : Poly a b} {V : Tail a b}
    (h' : rev D + V.r 0 ∈ span a b (fun _ _ s t => s<a ∧ t<b)) :
    ∀ e < a, ∀ g < a, ∀ h ≤ b, ∀ y < b,
    M G ((mono e h g y + mono g h e y) * rev D) = M G ((mono e h g y + mono g h e y) * V.r 0) := by
  intro e he g hg h _ y hy
  apply CharTwo.add_eq_zero.mp
  rw [← map_add,← mul_add]
  apply free_target
  exact span_mul (Submodule.add_mem _ (mono_mem (P:=fun _ _ u v => u<a ∧ v<b) ⟨hg,hy⟩)
    (mono_mem ⟨he,hy⟩)) h' (by intros; omega)

end
end Harborth.EvenGrid.Inject
end

/-! ### StartIdMove -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common (B1 K A s u)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ} {G : B1 a b} {D : Poly a b} {U V T : Tail a b}
set_option maxHeartbeats 700000

theorem start_delta_factor (e g y h : ℕ) :
    (xi : Poly a b) ∣ mono e y g h + mono g y e h := by
  have t := factor (X 0 : Poly a b) (X 2) e g e
  rw [show e+g-e = g by omega, min_eq_right (by omega)] at t
  rw [show mono e y g h + mono g y e h = ((X 0 : Poly a b)^e * (X 2)^g + (X 0)^g * (X 2)^e) * ((X 1)^y * (X 3)^h) by simp only [mono]; ring]
  exact dvd_mul_of_dvd_left t _

theorem start_exchange (reg : Regular G V) {e g y h : ℕ} (he : e < a) (hg : g < a)
    (hy : y < b) (hh : h ≤ b) :
    M G ((mono e h g y + mono g h e y) * V.r 0) =
    M G ((mono e y g h + mono g y e h) * V.r 0) := by
  have tx := factor (X 0 : Poly a b) (X 2) e g e
  have ty := factor (X 1 : Poly a b) (X 3) h y h
  rw [show e+g-e = g by omega,min_eq_right (by omega)] at tx
  rw [show h+y-h = y by omega,min_eq_right (by omega)] at ty
  have t : (wz : Poly a b) ∣ (mono e h g y + mono g h e y) + (mono e y g h + mono g y e h) := by
    rw [show (mono e h g y + mono g h e y) + (mono e y g h + mono g y e h) =
      ((X 0 : Poly a b)^e * (X 2)^g + (X 0)^g * (X 2)^e) *
        ((X 1)^h * (X 3)^y + (X 1)^y * (X 3)^h) by simp only [mono];ring]
    exact mul_dvd_mul tx ty
  obtain ⟨f,hf⟩ := t
  have high : wz*f ∈ span a b (fun x u s v => x < a ∧ s < a ∧ u ≤ b ∧ v ≤ b) := by
    rw [← hf]
    exact Submodule.add_mem _ (Submodule.add_mem _ (mono_mem (by omega)) (mono_mem (by omega)))
      (Submodule.add_mem _ (mono_mem (by omega)) (mono_mem (by omega)))
  have box : f ∈ span a b (tbox a b 0) := by
    rw [span_iff]
    intro m hm
    have h0 := quotient_bound high m hm 0 a (by intros; omega)
    have h1 := quotient_bound high m hm 1 b (by intros; omega)
    have h2 := quotient_bound high m hm 2 a (by intros; omega)
    have h3 := quotient_bound high m hm 3 b (by intros; omega)
    exact ⟨h2,h3,Or.inl ⟨rfl,h0,h1⟩⟩
  apply CharTwo.add_eq_zero.mp
  rw [← map_add,← add_mul,hf,mul_right_comm]
  exact reg.van 0 f box

end
end Harborth.EvenGrid.Inject
end

/-! ### MaskCol -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common Finset MvPolynomial
noncomputable section
variable {a b : ℕ} {J f : Poly a b}

def R (G : B1 a b) : Poly a b →ₗ[K a b] K a b := (Ordered.R G).comp tab.toLinearMap

def col (G : B1 a b) : Poly a b →ₗ[K a b] K a b where
  toFun f := ∑ i, weight (u (a:=a)) i ^ 2 *
    ∑ p, ∑ r ∈ univ.erase p, weight s p * weight s r * Path.entry G p i r i * tab f i p i r
  map_add' := by intros; simp [mul_add,sum_add_distrib]
  map_smul' := by
    intros
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => by ring

theorem col_apply (G : B1 a b) (f : Poly a b) :
    col G f = ∑ i, weight (u (a:=a)) i ^ 2 *
      ∑ p, ∑ r ∈ univ.erase p, weight s p * weight s r * Path.entry G p i r i * tab f i p i r := rfl

theorem col_eta (G : B1 a b) (f : Poly a b) : col G (eta * f) = 0 := by
  simp [col_apply,tab_apply,eta,CharTwo.add_self_eq_zero]

theorem col_eta_dvd (G : B1 a b) (hf : eta ∣ f) : col G f = 0 := by
  obtain ⟨g,rfl⟩ := hf
  exact col_eta G g

theorem R_col (G : B1 a b) (hv : Vanish G J) (f : Poly a b) :
    R G (xi * f * J) = col G (xi * f * J) := by
  rw [col_apply]
  change Ordered.slotSum G (tab _) = _
  rw [Ordered.slotSum,sum_comm]
  apply sum_congr rfl; intro i _
  rw [mul_sum]
  apply sum_congr rfl; intro p _
  rw [← sum_erase_add _ _ (mem_univ p),mul_sum]
  have e (q : A b) : tab (xi * f * J) i p q p = 0 := by
    simp [tab_apply,xi,CharTwo.add_self_eq_zero]
  simp only [e,mul_zero,sum_const_zero,add_zero]
  apply sum_congr rfl;intro r hr
  rw [sum_eq_single i]
  · ring
  · intro q _ hq
    have bits : ∀ z : F, z = 0 ∨ z = 1 := by decide
    rcases bits (G.R (.inl (p,i)) (.inl (r,q))) with eq|eq
    · simp [Path.entry,eq]
    simp [hv i p q r (mem_erase.mp hr).1.symm (Ne.symm hq) eq]
  simp

end
end Harborth.EvenGrid.Inject
end

/-! ### MaskRule -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common Finset MvPolynomial
noncomputable section
variable {a b : ℕ} {J f : Poly a b}

open Harborth.Common.Path
open Harborth.EvenGrid.Positive (bit)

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
      rw [G.incident _ _ (by simp) (by simp [Common.ends]),if_pos rfl]
    rw [G.separate _ _ (by simp [Common.ends,Ne.symm h]),CharTwo.add_self_eq_zero,if_neg h]
  by_cases h : i=q
  · subst q
    rw [G.incident _ _ (by simp) (by simp [Common.ends]),if_pos rfl]
  rw [G.separate _ _ (by simp [Common.ends,Ne.symm h]),CharTwo.add_self_eq_zero,if_neg h]

lemma spoke_pair (G : B1 a b) (x y : Path.Grid (K a b) a b) (h : cycle x ∨ cycle y) :
    Common.Path.pair (via G) x y = Common.Path.pair (spoke G) y x := by
  apply sub_eq_zero.mp
  rw [CharTwo.sub_eq_add]
  rcases h with hx|hy
  · rw [exchange]
    unfold Common.Path.pair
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
  unfold Common.Path.pair
  rw [← add_grid]
  apply sum_eq_zero; intro p _
  apply sum_eq_zero; intro i _
  apply mul_eq_zero_of_right
  dsimp only
  rw [← add_grid]
  simp only [spoke_flip]
  exact separated hy (fun r => algebraMap F _ (if p=r then 1 else 0))
    (fun q => algebraMap F _ (if i=q then 1 else 0))

lemma M_mono (G : B1 a b) (i j k l : ℕ) :
    M G (mono i j k l) = Common.Path.pair (spoke G) (mon s u i j) (mon s u k l) := by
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

end
end Harborth.EvenGrid.Inject
end

/-! ### MaskCentral -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common (B1 K)
open MvPolynomial
noncomputable section
variable {a b : ℕ} {G : B1 a b} {D : Poly a b}

lemma central_reverse (ha : 2 ≤ a) (hb : 2 ≤ b) (hv : Vanish G D)
    (hr : rev D = D) (hf : D ∈ four a b (2*a-1) (2*b-1) (a+b-2) (a+b-2))
    {x y s t : ℕ} (hx : x<a) (hy : y<b) (hs : s<a) (ht : t<b) :
    M G (wz * D * mono x y s t) = M G (wz * D * mono s t x y) := by
  have hw : (wz : Poly a b) ∈ four a b 2 2 3 3 := by
    rw [show (wz : Poly a b) = mono 1 1 0 0 + mono 1 0 0 1 +
        mono 0 1 1 0 + mono 0 0 1 1 by simp [wz,mono];ring]
    unfold four
    repeat' apply Submodule.add_mem
    all_goals exact mono_mem (by decide)
  have hc : (mono x y s t : Poly a b) ∈ central a b := mono_mem ⟨hx,hy,hs,ht⟩
  have hwd : wz * D ∈ four a b (2*a) (2*b) (a+b) (a+b) :=
    span_mul hw hf (by intros;omega)
  have hm : wz * D * mono x y s t ∈ four a b (4*a-2) (4*b-2) (2*a+2*b-2) (2*a+2*b-2) :=
    span_mul hwd hc (by intros;omega)
  have hz : R G (wz * D * mono x y s t) = 0 := by
    rw [show wz * D * mono x y s t = xi * (eta * mono x y s t) * D by
      rw [show (wz : Poly a b) = xi*eta by rfl];ring,R_col G hv]
    apply col_eta_dvd
    exact ⟨xi * mono x y s t * D,by ring⟩
  have eq (f g : Poly a b) : rev (f*g) = rev f * rev g := map_mul (rename flip) _ _
  rw [mask_rule G hm (by exact ⟨eta*D*mono x y s t,by
    rw [show (wz : Poly a b) = xi*eta by rfl];ring⟩),eq,eq,rev_wz,hr,rev_mono] at hz
  exact CharTwo.add_eq_zero.mp hz

theorem central_nonmax (ha : 2 ≤ a) (hb : 2 ≤ b) (hv : Vanish G D) (hr : rev D = D)
    (hf : D ∈ four a b (2*a-1) (2*b-1) (a+b-2) (a+b-2))
    (hs : ∀ x y s t : ℕ, x<a → y<b → s+1<a → t<b → M G (wz * D * mono x y s t)=0)
    (ht : ∀ x y s t : ℕ, x<a → y<b → s<a → t+1<b → M G (wz * D * mono x y s t)=0) :
    ∀ x<a, ∀ y<b, ∀ s<a, ∀ t<b, ¬(x+1=a ∧ y+1=b ∧ s+1=a ∧ t+1=b) →
      M G (wz * D * mono x y s t)=0 := by
  intro x hx y hy s h t k hn
  by_cases m : s+1<a
  · exact hs x y s t hx hy m k
  by_cases n : t+1<b
  · exact ht x y s t hx hy h n
  rw [central_reverse ha hb hv hr hf hx hy h k]
  by_cases u : x+1<a
  · exact hs s t x y h k u hy
  exact ht s t x y h k hx (by omega)

end
end Harborth.EvenGrid.Inject
end

/-! ### InjectAPI -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common (B1 K A s u)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ}

def Start (G : B1 a b) (T : Tail a b) (J : Poly a b) : Prop :=
  ∀ e < a, ∀ g < a, ∀ h ≤ b, ∀ y < b,
    col G (J * mono g y e h) = M G ((mono e y g h + mono g y e h) * T.r 0)

structure Ready (G : B1 a b) (T : Tail a b) (J : Poly a b) extends Core G T J where
  alt : diag J = 0
  start : Start G T J

end
end Harborth.EvenGrid.Inject
end

/-! ### DescentDiag -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common MvPolynomial Finset
noncomputable section
variable {a b : ℕ}
set_option maxHeartbeats 900000

theorem diag_of_grid (ha : 2 ≤ a) (hb : 2 ≤ b) {f : Poly a b}
    (hf : f ∈ span a b (fun x y s t => x+s+2 ≤ 2*a ∧ y+t+2 ≤ 2*b))
    (hz : ∀ i p, tab f i p i p = 0) : diag f = 0 := by
  classical
  have h : diag f ∈ span a b (fun i j s t => i ≤ 2*a-1 ∧ j ≤ 2*b-1 ∧ s = 0 ∧ t = 0) := by
    apply span_map (rename ![0,1,0,1]).toLinearMap hf
    rintro i j s t ⟨h₁,h₂⟩
    change diag (mono i j s t) ∈ _
    rw [show diag (mono i j s t : Poly a b) = mono (i+s) (j+t) 0 0 by
      simp [mono,diag,rename_X,pow_add]; ring]
    exact mono_mem ⟨by omega,by omega,rfl,rfl⟩
  let S : Fin 4 → Finset (K a b) := ![univ.image s,univ.image u,{0},{0}]
  apply eq_zero_of_eval_zero_at_prod_finset _ S
  · have bound : ∀ i : Fin 4, degreeOf i (diag f) ≤ ![2*a-1,2*b-1,0,0] i := by
      intro i
      apply degreeOf_le_iff.mpr
      intro m hm
      obtain ⟨u,v,w,z⟩ := span_iff.mp h m hm
      fin_cases i <;> simp [u,v,w,z]
    intro i
    apply lt_of_le_of_lt (bound i)
    fin_cases i <;> simp [S,card_image_of_injective _ Ordered.s_injective,card_image_of_injective _ Ordered.u_injective,A] <;> omega
  · intro z hz'
    obtain ⟨p,_,hp⟩ := mem_image.mp (show z 0 ∈ univ.image s from hz' 0)
    obtain ⟨q,_,hq⟩ := mem_image.mp (show z 1 ∈ univ.image u from hz' 1)
    have e : z ∘ ![0,1,0,1] = ![s p,u q,s p,u q] := by
      funext i
      fin_cases i <;> simp [hp,hq]
    rw [diag,eval_rename,e,← aeval_eq_eval]
    simpa only [tab_apply] using hz q p
end
end Harborth.EvenGrid.Inject
end

/-! ### DescentHalf -/
section
namespace Harborth.EvenGrid.Inject
open MvPolynomial Harborth.Common
noncomputable section
variable {a b : ℕ}

def pick : Poly a b →ₗ[K a b] Poly a b :=
  onMono fun x y s t => if x<s ∨ (x=s ∧ y<t) then mono x y s t else 0

def unfix : Poly a b →ₗ[K a b] Poly a b :=
  onMono fun x y _ _ => mono (x/2) (y/2) (x/2) (y/2)

def residualPart (f : Poly a b) := f + pick f + rev (pick (rev f))
theorem residual_mono (f : Poly a b) :
    unfix (diag (residualPart f)) = residualPart f := by
  induction f using by_mono with
  | h x y s t =>
    simp only [residualPart,pick,rev_mono,onMono_apply]
    split
    next h =>
      rw [CharTwo.add_self_eq_zero,if_neg (by omega)]
      simp [diag,rev]
    next h =>
      split
      next h' => simp [rev_mono,CharTwo.add_self_eq_zero,diag]
      next h' =>
        have hs : x=s := by omega
        have ht : y=t := by omega
        subst s t
        simp only [show rev (0 : Poly a b) = 0 by simp [rev],add_zero]
        have e : diag (mono x y x y : Poly a b) = mono (x+x) (y+y) 0 0 := by
          simp [diag,mono,rename_X,pow_add]; ring
        rw [e,unfix,onMono_apply,show (x+x)/2=x by omega,show (y+y)/2=y by omega]
  | z => simp [residualPart,diag,rev]
  | add f g i j =>
    have h : residualPart (f+g) = residualPart f + residualPart g := by
      simp only [residualPart,rev,map_add]; ac_rfl
    rw [h,show ∀ f g : Poly a b, diag (f+g) = diag f + diag g from
      fun _ _ => map_add (rename ![0,1,0,1]) _ _,map_add,i,j]
  | scale c f i =>
    simp only [residualPart,rev,diag,map_smul,← smul_add] at *
    rw [i]

theorem diag_rev (f : Poly a b) : diag (rev f) = diag f := by
  unfold diag rev
  rw [rename_rename]
  congr 2
  funext i
  fin_cases i <;> rfl

theorem split_half_strict {P : Pred} {f : Poly a b} (h : f ∈ span a b P) (s : rev f = f) (d : diag f = 0) :
    ∃ g ∈ span a b (fun x y s t => P x y s t ∧ ¬(x=s ∧ y=t)), f = g + rev g := by
  have u := residual_mono f
  unfold residualPart at u
  rw [s,show ∀ f g : Poly a b, diag (f+g) = diag f + diag g from
    fun _ _ => map_add (rename ![0,1,0,1]) _ _,diag_rev,
    show diag (f+pick f) = diag f + diag (pick f) from map_add (rename ![0,1,0,1]) _ _,
    d,zero_add,CharTwo.add_self_eq_zero,map_zero,add_assoc] at u
  refine ⟨pick f,?_,CharTwo.add_eq_zero.mp u.symm⟩
  apply span_map pick h
  intro x y s t m
  rw [pick,onMono_apply]
  split
  · exact mono_mem ⟨m,by omega⟩
  exact Submodule.zero_mem _
theorem split_half {P : Pred} {J : Poly a b} (h : J ∈ span a b P) (hs : rev J = J)
    (hd : diag J = 0) : ∃ N ∈ span a b P, J = N + rev N := by
  obtain ⟨N,hN,e⟩ := split_half_strict h hs hd
  exact ⟨N,span_mono (P:=fun x y s t => P x y s t ∧ ¬(x=s ∧ y=t)) (fun _ _ _ _ h => h.1) hN,e⟩
end
end Harborth.EvenGrid.Inject
end

/-! ### SymCap -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common (B1 K)
open MvPolynomial
noncomputable section
variable {a b : ℕ} {G : B1 a b} {U V : Tail a b} {D : Poly a b}

private theorem rim_high (eu : ∀ i, 0 < i → U.e i ∈ span a b (fun _ _ s t => s+1=a ∨ t+1=b))
    (i : ℕ) (hi : 0 < i) :
    U.r i ∈ span a b (fun _ _ s t => a ≤ s+1 ∨ b ≤ t+1) := by
  induction i using backwards U with
  | z i h => rw [h]; exact Submodule.zero_mem _
  | step i ih =>
    rw [U.recurs i,show (v : Poly a b) = mono 0 0 1 1 by simp [v,mono]]
    exact Submodule.add_mem _ (span_mono (by intros; omega) (eu _ hi))
      (shift_mem (ih (by omega)) (by intros; omega))

private theorem sum_at_zero (hu : Regular G U) (hv : Regular G V)
    (hc : D + (U.r 0 + rev (V.r 0)) ∈ central a b) (hs : rev D = D) :
    U.r 0 + V.r 0 ∈ central a b := by
  let L := span a b fun _ _ s t => s<a ∧ t<b
  have hl : central a b ≤ L := span_mono (by intros; omega)
  have hr : rev (D + (U.r 0 + rev (V.r 0))) ∈ L :=
    span_rev hc (by intros; omega)
  have add (f g : Poly a b) : rev (f+g) = rev f + rev g := map_add (rename flip) _ _
  rw [add,add,hs,rev_rev] at hr
  have lu : rev (U.r 0) ∈ L := span_rev (r_mem hu 0) (by rintro _ _ _ _ ⟨d,h⟩; omega)
  have lv : rev (V.r 0) ∈ L := span_rev (r_mem hv 0) (by rintro _ _ _ _ ⟨d,h⟩; omega)
  have low : U.r 0 + V.r 0 ∈ L := by
    have h := L.add_mem (L.add_mem (hl hc) hr) (L.add_mem lu lv)
    convert h using 1
    calc
      _ = (U.r 0 + V.r 0) + (D+D) + (rev (U.r 0)+rev (U.r 0)) + (rev (V.r 0)+rev (V.r 0)) := by
        simp [CharTwo.add_self_eq_zero]
      _ = _ := by ac_rfl
  have source : U.r 0 + V.r 0 ∈ span a b (fun x y _ _ => x<a ∧ y<b) :=
    Submodule.add_mem _ (span_mono (by rintro _ _ _ _ ⟨d,h⟩; omega) (r_mem hu 0))
      (span_mono (by rintro _ _ _ _ ⟨d,h⟩; omega) (r_mem hv 0))
  exact span_mono (by intros;omega) (span_both source low)

theorem sym_cap (hu : Regular G U) (hv : Regular G V)
    (hc : D + (U.r 0 + rev (V.r 0)) ∈ central a b) (hs : rev D = D)
    (eu : ∀ i, 0 < i → U.e i ∈ span a b (fun _ _ s t => s+1=a ∨ t+1=b))
    (ev : ∀ i, 0 < i → V.e i ∈ span a b (fun _ _ s t => s+1=a ∨ t+1=b)) :
    (∀ i, 0 < i → U.r i = V.r i) ∧ center U D ∈ central a b ∧ center V D ∈ central a b := by
  have h := sum_at_zero hu hv hc hs
  refine ⟨?_,?_,?_⟩
  · intro i hi
    induction i with
    | zero => omega
    | succ i ih =>
      have prev : U.r i + V.r i ∈ central a b := by
        by_cases e : i = 0
        · subst i; exact h
        rw [ih (by omega),CharTwo.add_self_eq_zero]
        exact Submodule.zero_mem _
      rw [U.recurs i,V.recurs i,add_add_add_comm,← mul_add] at prev
      have cur : U.e i + V.e i ∈ central a b :=
        Submodule.add_mem _ (span_mono (by unfold dim; intros;omega) (hu.size i))
          (span_mono (by unfold dim; intros;omega) (hv.size i))
      have lo := (central a b).add_mem cur prev
      rw [← add_assoc,CharTwo.add_self_eq_zero,zero_add] at lo
      have high : v * (U.r (i+1) + V.r (i+1)) ∈ span a b (fun _ _ s t => a ≤ s ∨ b ≤ t) := by
        rw [show (v : Poly a b) = mono 0 0 1 1 by simp [v,mono]]
        exact shift_mem (Submodule.add_mem _ (rim_high eu _ hi) (rim_high ev _ hi)) (by intros;omega)
      have eq : v * (U.r (i+1) + V.r (i+1)) = 0 := by
        by_contra hn
        obtain ⟨m,hm⟩ := support_nonempty.mpr hn
        have := span_iff.mp lo m hm
        have := span_iff.mp high m hm
        omega
      exact CharTwo.add_eq_zero.mp ((mul_eq_zero.mp eq).resolve_left (by simp [v]))
  · have hr : rev (U.r 0 + V.r 0) ∈ central a b := span_rev h (by intros;omega)
    rw [show ∀ f g : Poly a b, rev (f+g) = rev f + rev g from fun _ _ => map_add (rename flip) _ _] at hr
    have hh := (central a b).add_mem hc hr
    rw [add_assoc D,add_add_add_comm,CharTwo.add_self_eq_zero,add_zero] at hh
    exact hh
  · have hh := (central a b).add_mem hc h
    rw [add_assoc D,add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,add_comm (rev (V.r 0))] at hh
    exact hh

end
end Harborth.EvenGrid.Inject
end

/-! ### HalfOrth -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common (B1 K)
open MvPolynomial
noncomputable section
variable {a b : ℕ} {G : B1 a b} {U : Tail a b} {D Z : Poly a b}
set_option maxHeartbeats 1000000

theorem half_orth (sym : rev D = D) (alt : diag D = 0)
    (hd : D ∈ four a b (2*a-1) (2*b-1) (a+b-2) (a+b-2))
    (hc : center U D ∈ central a b)
    (hu : U.r 0 ∈ four a b (2*a-1) (2*b-1) (a+b-2) (a+b-1))
    (hz : Z ∈ four a b (2*a-1) (2*b-1) (a+b-1) (a+b-2))
    (add : U.r 0 + Z ∈ central a b) (test : M G (wz * D * Z) = 0)
    (rest : ∀ x < a, ∀ y < b, ∀ s < a, ∀ t < b,
      ¬(x+1=a ∧ y+1=b ∧ s+1=a ∧ t+1=b) → M G (wz * D * mono x y s t) = 0) :
    ∃ N, D = N + rev N ∧ N ∈ span a b (fun x _ s _ => x+s+2 ≤ 2*a) ∧
      xi * X 1 * D * N ∈ four a b (4*a-2) (4*b-2) (2*(a+b)-2) (2*(a+b)-2) ∧
      M G (wz * D * N) = 0 := by
  have symC : rev (center U D) = center U D := by
    have e (f g : Poly a b) : rev (f+g) = rev f + rev g := map_add (rename flip) _ _
    rw [center,e,e,sym,rev_rev,add_comm (rev _)]
  have altC : diag (center U D) = 0 := by
    have e (f g : Poly a b) : diag (f+g) = diag f + diag g := map_add (rename ![0,1,0,1]) _ _
    rw [center,e,e,alt,diag_rev,CharTwo.add_self_eq_zero,add_zero]
  unfold central at hc add
  unfold four at hd hu hz
  obtain ⟨C,hC,e⟩ := split_half_strict hc symC altC
  let N := U.r 0 + C
  have hN : N ∈ four a b (2*a-1) (2*b-1) (a+b-1) (a+b-1) :=
    Submodule.add_mem _ (span_mono (by intros;omega) hu) (span_mono (by intros;omega) hC)
  unfold four at hN
  refine ⟨N,?_,span_mono (by intros;omega) hN,?_,?_⟩
  · unfold N
    rw [show rev (U.r 0+C) = rev (U.r 0)+rev C from map_add (rename flip) _ _,
      add_add_add_comm,←e,center,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
  · have w : (xi * X 1 : Poly a b) ∈ span a b (fun x y s t =>
        x+s=1 ∧ y+t=1 ∧ x+t ≤ 1 ∧ y+s ≤ 2) := by
      rw [show (xi * X 1 : Poly a b) = mono 1 1 0 0 + mono 0 1 1 0 by simp [mono,xi];ring]
      exact Submodule.add_mem _ (mono_mem (by decide)) (mono_mem (by decide))
    unfold four
    exact span_mul (span_mul (R:=fun x y s t =>
      x+s < 2*a ∧ y+t < 2*b ∧ x+t+1 < a+b ∧ y+s < a+b)
      w hd (by intros;omega)) hN (by intros;omega)
  · let P : Pred := fun x y s t => ¬(x+1=a ∧ y+1=b ∧ s+1=a ∧ t+1=b)
    have h : U.r 0 + Z ∈ span a b P :=
      Submodule.add_mem _ (span_mono (by unfold P;intros;omega) hu)
        (span_mono (by unfold P;intros;omega) hz)
    have mid : M G (wz * D * (U.r 0 + Z)) = 0 := by
      apply span_test (span_both add h)
      rintro x y s t ⟨⟨hx,hy,hs,ht⟩,hn⟩
      exact rest x hx y hy s hs t ht hn
    have tail : M G (wz * D * C) = 0 := by
      apply span_test hC
      rintro x y s t ⟨⟨hx,hy,hs,ht⟩,hn⟩
      exact rest x hx y hy s hs t ht (by omega)
    rw [mul_add,map_add,test,add_zero] at mid
    unfold N
    rw [mul_add,map_add,mid,tail,add_zero]

end
end Harborth.EvenGrid.Inject
end

/-! ### HalfCalcAlgebra -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common (B1 K A s u)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ} {G : B1 a b} {J N : Poly a b}
set_option maxHeartbeats 700000

private theorem symmetric_half (decomp : J = N + rev N) : rev J = J := by
  rw [decomp]
  change rename flip _ = _
  rw [map_add]
  exact (congrArg (rev N + ·) (rev_rev N)).trans (add_comm ..)

theorem half_col (van : Vanish G J) (decomp : J = N + rev N)
    (sym : col G (X 0 * X 3 * J * N) = col G (rev (X 0 * X 3 * J * N))) :
    col G (mono 0 1 1 0 * J^2) = R G (xi * X 1 * J * N) := by
  have sj := symmetric_half decomp
  have r : rev (X 0 * X 3 * J * N) = X 2 * X 1 * J * rev N := by
    unfold rev at sj ⊢
    simp only [map_mul,rename_X,sj]
    rfl
  rw [r] at sym
  have e := col_eta G (X 0 * J * N)
  rw [eta,add_mul,map_add,← CharTwo.sub_eq_add,sub_eq_zero] at e
  have h : col G (X 0 * X 1 * J * N) = col G (X 2 * X 1 * J * rev N) := by
    rw [← sym,show X 0 * X 1 * J * N = X 1 * (X 0 * J * N) by ring,e]
    congr 1; ring
  rw [show xi * X 1 * J * N = xi * (X 1 * N) * J by ring,R_col G van]
  have eq : mono 0 1 1 0 * J^2 = X 2 * X 1 * J * N + X 2 * X 1 * J * rev N := by
    rw [decomp]; simp only [mono]; ring
  rw [eq,map_add,← h,← map_add,xi]
  congr 1; ring

theorem half_mask (decomp : J = N + rev N)
    (orth : M G (wz * J * N) = 0)
    (mask : R G (xi * X 1 * J * N) =
      M G (xi * X 1 * J * N) + M G (rev (xi * X 1 * J * N))) :
    R G (xi * X 1 * J * N) = M G (xi * X 3 * J^2) := by
  have sj := symmetric_half decomp
  have r : rev (xi * X 1 * J * N) = xi * X 3 * J * rev N := by
    unfold rev at sj ⊢
    simp only [xi,map_mul,map_add,rename_X,sj]
    change (X 2 + X 0) * X 3 * J * rename flip N = _
    rw [add_comm]
  rw [mask,r,← map_add]
  have eq : xi * X 1 * J * N + xi * X 3 * J * rev N =
      wz * J * N + xi * X 3 * J^2 := by
    have t : rev N = J - N := by rw [decomp,add_comm,add_sub_cancel_right]
    rw [t,CharTwo.sub_eq_add]
    simp only [xi,wz]
    ring
  rw [eq,map_add,orth,zero_add]

end
end Harborth.EvenGrid.Inject
end

/-! ### DivisionDefs -/
section
namespace Harborth.EvenGrid.Inject.Division
open Harborth.Common (B1 K A)
open MvPolynomial Finset
noncomputable section
variable {a b j : ℕ} {G : B1 a b} {T : Tail a b} {J f g : Poly a b}

def coeffs (T : Tail a b) (j : ℕ) : Poly a b :=
  ∑ l ∈ Ico j (a+b+1), l.choose j • (mono (l-j) l 0 0 * T.e l)

def next (T : Tail a b) (j : ℕ) : Poly a b :=
  ∑ l ∈ Ico j (a+b+1), l.choose j • (mono (l-j) l 0 0 * T.r (l+1))

def theta : Poly a b := X 0 * X 1 + v

theorem nmem {P : Pred} {f : Poly a b} (n : ℕ) (h : f ∈ span a b P) :
    n • f ∈ span a b P := by
  induction n with
  | zero => rw [zero_nsmul]; exact Submodule.zero_mem _
  | succ n ih => rw [succ_nsmul]; exact Submodule.add_mem _ ih h

def rho : Poly a b →ₐ[K a b] Poly a b := rename ![2,1,0,3]

theorem rho_mono (x y s t : ℕ) :
    rho (mono x y s t : Poly a b) = mono s y x t := by
  simp [rho,mono,rename_X]; ac_rfl

theorem rho_rho (f : Poly a b) : rho (rho f) = f := by
  induction f using by_mono with
  | h => rw [rho_mono,rho_mono]
  | z => simp
  | add _ _ i j => simp only [map_add,i,j]
  | scale _ _ i => simp only [map_smul,i]

theorem rho_xi : rho (xi : Poly a b) = xi := by simp [rho,xi,rename_X,add_comm]

theorem py_rev (f : Poly a b) : py 0 (rev f) = rho (py 0 f) := by
  induction f using by_mono with
  | h => rw [rev_mono]; simp [py,onMono_apply,rho_mono,add_comm]
  | z => simp [rev]
  | add _ _ i j => simp only [rev,map_add] at *; rw [i,j]
  | scale _ _ i => simp only [rev,map_smul] at *; rw [i]

theorem py_dvd (f : Poly a b) : eta ∣ f + py 0 f := by
  induction f using by_mono with
  | h x y s t =>
    have h := dvd_mul_of_dvd_right (factor (X 1 : Poly a b) (X 3) y t 0) (X 0^x * X 2^s)
    rw [py,onMono_apply]
    unfold eta mono
    convert h using 1
    ring
  | z => simp
  | add _ _ i j => rw [map_add,add_add_add_comm]; exact dvd_add i j
  | scale _ _ i =>
    rw [map_smul,← smul_add,smul_eq_C_mul]
    exact dvd_mul_of_dvd_right i _

theorem col_py (G : B1 a b) (f g : Poly a b) :
    col G (py 0 f * g) = col G (f * g) := by
  obtain ⟨u,hu⟩ := py_dvd f
  apply CharTwo.add_eq_zero.mp

  rw [add_comm,← map_add,← add_mul,hu,mul_assoc,col_eta]

def bounds (a b j : ℕ) : Pred := fun x y s t =>
  x+s+j+1 < 2*a ∧ y+1 < 2*b ∧ t = 0

theorem split_center (T : Tail a b) (J : Poly a b) :
    J = center T J + (T.r 0 + rev (T.r 0)) := by
  rw [center,add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem J_mem (H : Ready G T J) :
    J ∈ span a b (fun x y s t => x+s+1 < 2*a ∧ y+t+1 < 2*b ∧ x+t+1 < a+b ∧ y+s+1 < a+b) := by
  rw [split_center T J]
  have q := r_mem H.toRegular 0
  exact Submodule.add_mem _ (span_mono (by intros; omega) H.cen)
    (Submodule.add_mem _ (span_mono (by rintro _ _ _ _ ⟨d,h⟩; omega) q)
      (span_rev q (by rintro _ _ _ _ ⟨d,h⟩; omega)))

theorem initial_bound (H : Ready G T J) : py 0 J ∈ span a b (bounds a b 0) := by
  apply span_map (py 0) (J_mem H)
  intro x y s t h
  rw [py,onMono_apply]; apply mono_mem; unfold bounds; omega

theorem divide_bound (hf : f ∈ span a b (bounds a b j)) :
    ∃ g ∈ span a b (bounds a b (j+1)), f + px 0 f = xi*g := by
  induction hf using Submodule.span_induction with
  | mem f m =>
    obtain ⟨x,y,s,t,h,rfl⟩ := m
    rw [px,onMono_apply]
    simp only [Nat.sub_zero,Nat.min_zero]
    unfold bounds at h
    induction s generalizing x with
    | zero => exact ⟨0,Submodule.zero_mem _,by rw [Nat.add_zero,CharTwo.add_self_eq_zero,mul_zero]⟩
    | succ s ih =>
      obtain ⟨g,m,q⟩ := ih (x+1) (by omega)
      refine ⟨mono x y s t + g,Submodule.add_mem _ (mono_mem (by unfold bounds; omega)) m,?_⟩
      rw [mul_add,← q,show x+1+s=x+(s+1) by omega,
        show xi * (mono x y s t : Poly a b) = mono x y (s+1) t + mono (x+1) y s t by
          simp only [xi,mono,pow_succ]; ring]
      rw [add_assoc,← add_assoc (mono (x+1) y s t),CharTwo.add_self_eq_zero,zero_add]
  | zero => exact ⟨0,Submodule.zero_mem _,by simp⟩
  | add _ _ _ _ i k =>
    obtain ⟨u,m,h⟩ := i
    obtain ⟨v,n,l⟩ := k
    exact ⟨u+v,Submodule.add_mem _ m n,by rw [map_add,add_add_add_comm,h,l,mul_add]⟩
  | smul c _ _ i =>
    obtain ⟨u,m,h⟩ := i
    exact ⟨c • u,Submodule.smul_mem _ c m,by rw [map_smul,← smul_add,h,mul_smul_comm]⟩

def line (H : Ready G T J) :
    (j : ℕ) → ↥(span a b (bounds a b j))
  | 0 => ⟨py 0 J,initial_bound H⟩
  | j+1 => ⟨(divide_bound (line H j).property).choose,
    (divide_bound (line H j).property).choose_spec.1⟩

def term (H : Ready G T J) (j : ℕ) : Poly a b := (EvenGrid.Inject.Division.line H j).val

theorem term_zero (H : Ready G T J) : term H 0 = py 0 J := by rw [term,EvenGrid.Inject.Division.line]

theorem term_succ (H : Ready G T J) (j : ℕ) :
    term H j + px 0 (term H j) = xi * term H (j+1) := by
  unfold term
  rw [EvenGrid.Inject.Division.line]
  exact (divide_bound (EvenGrid.Inject.Division.line H j).property).choose_spec.2

def moment (H : Ready G T J) (j : ℕ) : Prop :=
  ∀ e < a, ∀ g < a, ∀ h ≤ b, ∀ i < b,
    col G (term H j * mono g i e h) =
    M G ((mono e i g h + mono g i e h) * shift T j)

structure Valid (H : Ready G T J) (j : ℕ) : Prop where
  symm : rho (term H j) = term H j
  diag : px 0 (term H j) = 0
  tests : moment H j

theorem Valid.eq {H : Ready G T J} {j : ℕ} (v : Valid H j) :
    term H j = xi * term H (j+1) := by simpa only [v.diag,add_zero] using term_succ H j

theorem Valid.next_symm {H : Ready G T J} {j : ℕ} (v : Valid H j) :
    rho (term H (j+1)) = term H (j+1) := by
  apply mul_left_cancel₀ (show (xi : Poly a b) ≠ 0 from left_ne_zero_of_mul wz_ne)
  rw [← rho_xi (a:=a) (b:=b)] -- both factors agree
  rw [← map_mul,rho_xi,← v.eq,v.symm]

def test (G : B1 a b) (T : Tail a b) (j : ℕ) (f : Poly a b) :=
  M G (xi * X 3 * shift T j * f)

def Alternation (H : Ready G T J) : Prop :=
  ∀ j, Valid H j → px 0 (term H (j+1)) = 0

def Expansion (H : Ready G T J) : Prop :=
  ∀ j, (∀ r ≤ j, Valid H r) → px 0 (term H (j+1)) = 0 →
  col G (mono 0 1 1 0 * (term H (j+1))^2) =
    col G (J * (xi * X 3 * shift T (2*(j+1)))) + test G T (2*(j+1)) (center T J) +
    ∑ r ∈ range (2*(j+1)), test G T (r+1)
      (coeffs T (2*(j+1)-(r+1)) + rev (coeffs T (2*(j+1)-(r+1))))

end
end Harborth.EvenGrid.Inject.Division
end

/-! ### DivisionShift -/
section
namespace Harborth.EvenGrid.Inject.Division
open Harborth.Common (B1 K A)
open MvPolynomial Finset
noncomputable section
variable {a b j : ℕ} {G : B1 a b} {T : Tail a b} {J f g : Poly a b}

theorem shift_next (h : Regular G T) (j : ℕ) : shift T (j+1) = X 1 * next T j := by
  rw [shift,if_neg (by omega),next,← sum_Ico_add' _ j (a+b) 1]
  by_cases k : j ≤ a+b
  · rw [sum_Ico_succ_top k]
    have stopT := stop h (i:=a+b+1) (by omega)
    rw [stopT,mul_zero,nsmul_zero,add_zero,mul_sum]
    apply sum_congr rfl
    intro l _
    rw [Nat.add_sub_cancel,Nat.add_sub_cancel,Nat.add_sub_add_right,mul_smul_comm]
    simp only [mono,pow_succ]
    congr 1
    ring
  · simp [Ico_eq_empty_of_le (show a+b ≤ j by omega),
      Ico_eq_empty_of_le (show a+b+1 ≤ j by omega)]

theorem pascal (T : Tail a b) (j : ℕ) :
    (∑ l ∈ Ico j (a+b+1), l.choose j • (mono (l-j) l 0 0 * T.r l)) =
      shift T j + X 0 * shift T (j+1) := by
  by_cases k : j < a+b+1
  · rw [sum_eq_sum_Ico_succ_bot k,show shift T (j+1) = ∑ l ∈ Ico (j+1) (a+b+1), (l-1).choose j • (mono (l-(j+1)) l 0 0 * T.r l) by simp [shift],mul_sum]
    by_cases z : j = 0
    · subst j
      rw [shift_zero]
      simp only [Nat.choose_zero_right,Nat.sub_zero,one_nsmul,show (mono 0 0 0 0 : Poly a b) = 1 by simp [mono],
        one_mul]
      congr 1
      apply sum_congr rfl
      intro l hl
      have := mem_Ico.mp hl
      simp only [mono,show (X 0 : Poly a b)^l = X 0^(l-1) * X 0 by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
      ring
    · rw [shift,if_neg z,sum_eq_sum_Ico_succ_bot k,Nat.choose_self,Nat.choose_self]
      simp only [one_nsmul]
      rw [add_assoc (mono _ _ _ _ * _),← sum_add_distrib]
      congr 1
      apply sum_congr rfl
      intro l hl
      have := mem_Ico.mp hl
      have eq : l.choose j = (l-1).choose (j-1) + (l-1).choose j := by
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ l),Nat.sub_add_cancel (by omega : 1 ≤ j)]
          using Nat.choose_succ_succ (l-1) (j-1)
      rw [eq,add_nsmul,mul_smul_comm]
      congr 2
      simp only [mono,show l-j = l-(j+1)+1 by omega,pow_succ]; ring
  · have z : j ≠ 0 := by omega
    simp [shift,z,Ico_eq_empty_of_le (show a+b+1 ≤ j by omega),
      Ico_eq_empty_of_le (show a+b+1 ≤ j+1 by omega)]

theorem step (h : Regular G T) (j : ℕ) : shift T j = coeffs T j + theta * next T j := by
  have eq : coeffs T j + v * next T j =
      ∑ l ∈ Ico j (a+b+1), l.choose j • (mono (l-j) l 0 0 * T.r l) := by
    rw [coeffs,next,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro l _
    rw [T.recurs l,mul_add,nsmul_add,mul_smul_comm,mul_left_comm v]
  rw [theta,add_mul,add_comm (X 0 * X 1 * _),← add_assoc,eq,pascal,shift_next h,
    mul_assoc,add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem coeffs_mem (H : Regular G T) (j : ℕ) :
    coeffs T j ∈ span a b (fun x y s t => x+j<a ∧ y<b ∧ s<a ∧ t<b) := by
  apply Submodule.sum_mem
  intro l h
  have := (mem_Ico.mp h).1
  apply nmem
  apply shift_mem (H.size l)
  unfold dim; intros; omega

theorem shift_bound (H : Regular G T) (j : ℕ) :
    shift T j ∈ span a b (fun x y s t => ∃ d, x+j+d<a ∧ y+d<b ∧ s<a+d ∧ t<b+d) := by
  by_cases h : j=0
  · subst j; rw [shift_zero]
    exact span_mono (by rintro x y s t ⟨d,k⟩; exact ⟨d,by omega⟩) (r_mem H 0)
  rw [shift,if_neg h]
  apply Submodule.sum_mem
  intro l hl
  have := (mem_Ico.mp hl).1
  apply nmem
  apply shift_mem (r_mem H l)
  rintro x y s t ⟨d,k⟩
  exact ⟨d,by omega⟩

end
end Harborth.EvenGrid.Inject.Division
end

/-! ### DivisionTests -/
section
namespace Harborth.EvenGrid.Inject.Division
open Harborth.Common (B1 K A)
open MvPolynomial Finset
noncomputable section
variable {a b j : ℕ} {G : B1 a b} {T : Tail a b} {J f g : Poly a b}

theorem shift_test (H : Regular G T) (r : ℕ)
    (h : f ∈ span a b (fun x y s t => x<a ∧ s<a ∧ y<b ∧ t<b ∧ (y+1<b ∨ s+1<a))) :
    M G (wz * shift T r * f) = 0 := by
  by_cases z : r=0
  · subst r
    rw [shift_zero]
    exact H.van _ _ (span_mono (by unfold tbox; intros; omega) h)
  simp only [shift,if_neg z,mul_sum,sum_mul,map_sum,mul_smul_comm,smul_mul_assoc,map_nsmul]
  refine sum_eq_zero fun l hl => ?_
  have p := (mem_Ico.mp hl).1
  have k := H.van l _ (shift_mem (x:=l-r) (y:=l) (s:=0) (t:=0) h
    (by unfold tbox; intros; omega))
  rw [show wz * (mono (l-r) l 0 0 * T.r l) * f =
    wz * T.r l * (mono (l-r) l 0 0 * f) by ac_rfl,k,nsmul_zero]

theorem next_test (H : Regular G T) (r : ℕ) (h : f ∈ central a b) :
    M G (wz * next T r * f) = 0 := by
  simp only [next,mul_sum,sum_mul,map_sum,mul_smul_comm,smul_mul_assoc,map_nsmul]
  refine sum_eq_zero fun l hl => ?_
  have p := (mem_Ico.mp hl).1
  have k := H.van (l+1) _ (shift_mem (x:=l-r) (y:=l) (s:=0) (t:=0) h
    (by unfold tbox; intros; omega))
  rw [show wz * (mono (l-r) l 0 0 * T.r (l+1)) * f =
    wz * T.r (l+1) * (mono (l-r) l 0 0 * f) by ac_rfl,k,nsmul_zero]

def width (a b : ℕ) : Pred := fun x y s t => x<a ∧ s<a ∧ y<b ∧ t≤b

theorem free_wz (H : Regular G T) (r : ℕ)
    (h : f ∈ span a b (fun x y s t => x≤a ∧ s≤a ∧ y<b ∧ t≤b)) (d : wz ∣ f) :
    M G (shift T r * f) = 0 := by
  obtain ⟨w,rfl⟩ := d
  rw [mul_left_comm,← mul_assoc]
  apply shift_test H
  apply span_iff.mpr
  intro m hm
  have x := quotient_bound h m hm 0 a (fun _ p => p.1)
  have y := quotient_bound h m hm 1 (b-1) (by intros; omega)
  have s := quotient_bound h m hm 2 a (fun _ p => p.2.1)
  have t := quotient_bound h m hm 3 b (fun _ p => p.2.2.2)
  omega

theorem split_free (H : Regular G T) (r : ℕ) (h : f ∈ span a b (width a b)) (d : eta ∣ f) :
    M G (xi * shift T r * f) = 0 := by
  rw [mul_comm xi,mul_assoc]
  exact free_wz H r (span_mul xi_mem h (by unfold width; intros; omega))
    (mul_dvd_mul (dvd_refl _) d)

end
end Harborth.EvenGrid.Inject.Division
end

/-! ### DivisionMove -/
section
namespace Harborth.EvenGrid.Inject.Division
open Harborth.Common (B1 K A)
open MvPolynomial Finset
noncomputable section
variable {a b j : ℕ} {G : B1 a b} {T : Tail a b} {J f g : Poly a b}

theorem swap_pair {U : Type} {n : ℕ} (f : ℕ → ℕ → U)
    (step : ∀ x y, x < n → y < n → f (x+1) y = f x (y+1))
    {e g : ℕ} (he : e ≤ n) (hg : g ≤ n) : f e g = f g e := by
  have aux (d : ℕ) : ∀ x y, x+d ≤ n → y+d ≤ n → f (x+d) y = f x (y+d) := by
    induction d with
    | zero => intros; rfl
    | succ d ih =>
      intro x y hx hy
      rw [← Nat.add_assoc,step _ _ (by omega) (by omega),ih _ _ (by omega) (by omega),
        show y+1+d=y+(d+1) by omega]
  rcases le_total e g with h|h
  · simpa [Nat.add_sub_of_le h] using (aux (g-e) e e (by omega) (by omega)).symm
  · simpa [Nat.add_sub_of_le h] using aux (e-g) g g (by omega) (by omega)

set_option maxHeartbeats 700000 in
theorem move_mono (H : Regular G T) (r : ℕ) {x y s t : ℕ}
    (hx : x+1<a) (hs : s+1<a) (hy : y<b) (ht : t≤b) :
    M G (xi * shift T r * mono x y s t) =
    M G (xi * shift T (r+1) * (xi * mono x y s t)) := by
  have z (y t : ℕ) (ht : t<b) : M G (xi * coeffs T r * mono x y s t) = 0 := by
    have u : xi * coeffs T r ∈ span a b (fun _ _ s t => s≤a ∧ t<b) :=
      span_mul xi_mem (coeffs_mem H r) (by intros; omega)
    exact free_target G (span_mul u
      (mono_mem (P:=fun _ _ s t => s+1<a ∧ t<b) ⟨hs,ht⟩) (by intros; omega))
  have w (y t : ℕ) (ht : t<b) : M G (xi * shift T r * mono x y s t) =
      M G (xi * theta * next T r * mono x y s t) := by
    rw [step H r,mul_add,add_mul,map_add,z y t ht,zero_add,mul_assoc xi theta]
  rcases ht.eq_or_lt with h|h
  · have l : t = t-1+1 := by omega
    have e : M G (xi * shift T r * mono x y s t) =
        M G (xi * shift T r * mono x (y+1) s (t-1)) := by
      apply CharTwo.add_eq_zero.mp
      rw [← map_add]
      have m := shift_test (f:=mono x y s (t-1)) H r (mono_mem (by omega))
      apply Eq.trans _ m
      congr 1
      simp only [mono,pow_succ,wz,xi,show (X 3 : Poly a b)^t=X 3^(t-1)*X 3 by
        rw [← pow_succ,← l]]
      ring
    rw [e,w _ _ (by omega)]
    apply CharTwo.add_eq_zero.mp
    rw [← map_add]
    have m := shift_test (f:=mono (x+1) y s (t-1)) H (r+1) (mono_mem (by omega))
    rw [shift_next H] at m ⊢
    apply Eq.trans _ m
    congr 1
    simp only [theta,v,mono,pow_succ,wz,xi,show (X 3 : Poly a b)^t=X 3^(t-1)*X 3 by
      rw [← pow_succ,← l]]
    ring_nf
    simp [show (3 : Poly a b) = 1 by rw [show (3 : Poly a b) = 2+1 by ring,show (2 : Poly a b) = 0 from CharTwo.two_eq_zero,zero_add],show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]
  · rw [w _ _ h,shift_next H]
    apply CharTwo.add_eq_zero.mp
    rw [← map_add]
    have m := next_test (f:=mono x y (s+1) t) H r (mono_mem (by omega))
    apply Eq.trans _ m
    congr 1
    simp only [theta,v,mono,pow_succ,wz,xi]
    ring_nf
    simp [show (3 : Poly a b) = 1 by rw [show (3 : Poly a b) = 2+1 by ring,show (2 : Poly a b) = 0 from CharTwo.two_eq_zero,zero_add],show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]

theorem move (H : Regular G T) (r : ℕ) (f : Poly a b)
    (h : f ∈ span a b (fun x y s t => x<a ∧ s<a ∧ y<b ∧ t≤b)) :
    M G (shift T r * (f + rho f)) = M G (xi * shift T (r+1) * (f + rho f)) := by
  induction h using Submodule.span_induction with
  | mem f m =>
    obtain ⟨e,y,g,t,p,rfl⟩ := m
    rw [rho_mono]
    let F (x s : ℕ) := M G (shift T r * mono x y s t) +
      M G (xi * shift T (r+1) * mono x y s t)
    have q : F e g = F g e := by
      apply swap_pair (n:=a-1) F _ (by omega) (by omega)
      intro x s hx hs
      apply CharTwo.add_eq_zero.mp
      unfold F
      rw [add_add_add_comm,← map_add,← map_add,← mul_add,← mul_add,
        show (mono (x+1) y s t : Poly a b) + mono x y (s+1) t = xi * mono x y s t by
          simp [mono,xi,pow_succ]; ring,
        ← mul_assoc (shift T r),mul_comm (shift T r) xi,
        move_mono H r (by omega) (by omega) p.2.2.1 p.2.2.2,CharTwo.add_self_eq_zero]
    apply CharTwo.add_eq_zero.mp
    rw [mul_add,mul_add,map_add,map_add,add_add_add_comm]
    exact CharTwo.add_eq_zero.mpr q
  | zero => simp
  | add _ _ _ _ i k => rw [map_add,add_add_add_comm,mul_add,mul_add (xi * _),map_add,map_add,i,k]
  | smul _ _ _ i => rw [map_smul,← smul_add,mul_smul_comm,mul_smul_comm,map_smul,map_smul,i]

end
end Harborth.EvenGrid.Inject.Division
end

/-! ### DivisionMask -/
section
namespace Harborth.EvenGrid.Inject.Division
open Harborth.Common (B1 K A)
open MvPolynomial Finset
noncomputable section
variable {a b j : ℕ} {G : B1 a b} {T : Tail a b} {J f g : Poly a b}

theorem cross (H : Regular G T) {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    M G (wz * shift T i * rev (shift T j)) = 0 := by
  have h : rev (shift T j) ∈ span a b (fun x y s t =>
      ∃ d, s+j+d<a ∧ t+d<b ∧ x<a+d ∧ y<b+d) :=
    span_rev (shift_bound H j) (by intros; assumption)
  rw [show shift T i = ∑ l ∈ Ico i (a+b+1),
    (l-1).choose (i-1) • (mono (l-i) l 0 0 * T.r l) by rw [shift,if_neg hi.ne']]
  simp only [mul_sum,sum_mul,map_sum,mul_smul_comm,smul_mul_assoc,map_nsmul]
  refine sum_eq_zero fun l hl => ?_
  have ll := (mem_Ico.mp hl).1
  suffices M G (wz * (mono (l-i) l 0 0 * T.r l) * rev (shift T j)) = 0 by
    rw [this,nsmul_zero]
  apply span_test h
  rintro x y s t ⟨d,p⟩
  have e (l x y s t : ℕ) :
      M G (wz * T.r l * mono x y s t) =
      phi G T ⟨l,x,y+1,s,t⟩ + phi G T ⟨l,x,y,s,t+1⟩ := by
    rw [phi,phi,← map_add]
    congr 1
    simp only [mono,wz,xi,pow_succ]; ring
  rw [show wz * (mono (l-i) l 0 0 * T.r l) * mono x y s t =
      wz * T.r l * (mono (l-i) l 0 0 * mono x y s t) by ac_rfl,
    mono_mul,zero_add,zero_add,e,many_steps H (j:=d) (by omega) (by omega),
    many_steps H (l:=l) (j:=d) (by omega) (by omega),
    show t+1+d=t+d+1 by omega,← e]
  exact H.van _ _ (mono_mem (by unfold tbox; omega))

theorem free_rev (H : Regular G T) (hj : 0 < j)
    (h : f ∈ span a b (fun _ _ s t => s<a ∧ t<b)) :
    M G (xi * X 1 * f * rev (shift T j)) = 0 := by
  have m : xi * X 1 * f ∈ span a b (fun _ _ s t => s≤a ∧ t<b) := by
    rw [mul_assoc,show (X 1 : Poly a b) = mono 0 1 0 0 by simp [mono]]
    exact span_mul xi_mem (shift_mem (Q:=fun _ _ s t => s<a ∧ t<b) h
      (by intros; omega)) (by intros; omega)
  have q : rev (shift T j) ∈ span a b (fun _ _ s t => s+j<a ∧ t<b) :=
    span_rev (shift_bound H j) (by rintro _ _ _ _ ⟨d,p⟩; omega)
  exact free_target G (span_mul m q (by intros; omega))

theorem mask (H : Ready G T J) (hj : 2 ≤ j) :
    col G (J * (xi * X 3 * shift T j)) + test G T j (center T J) =
      test G T j (shift T 0) + test G T j (rev (shift T 0)) +
      M G (xi * X 1 * shift T 0 * rev (shift T j)) := by
  have m : xi * X 3 * shift T j ∈ span a b
      (fun x y s t => x+s+1 < 2*a ∧ y+t < 2*b ∧ x+t+1 < a+b ∧ y+s < a+b) := by
    have u : xi * X 3 ∈ span a b (fun x y s t => x+s=1 ∧ y=0 ∧ t=1) := by
      rw [mul_comm,show (X 3 : Poly a b) = mono 0 0 0 1 by simp [mono]]
      exact shift_mem xi_mem (by intros; omega)
    exact span_mul u (shift_bound H.toRegular j) (by rintro _ _ _ _ _ _ _ _ _ ⟨_,_⟩; omega)
  have k : J * (xi * X 3 * shift T j) ∈ four a b (4*a-2) (4*b-2) (2*a+2*b-2) (2*a+2*b-2) :=
    span_mul (J_mem H) m (by intros; omega)
  have e := mask_rule G k (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
  have z : M G (xi * X 1 * (center T J + rev (T.r 0)) * rev (shift T j)) = 0 :=
    free_rev H.toRegular (by omega) (Submodule.add_mem _ (span_mono (by intros; omega) H.cen)
      (span_rev (r_mem H.toRegular 0) (by rintro _ _ _ _ ⟨d,p⟩; omega)))

  have r : rev (J * (xi * X 3 * shift T j)) =
      xi * X 1 * J * rev (shift T j) := by
    have v : rev (xi : Poly a b) = xi := by simp [rev,flip,xi,add_comm]
    rw [rev,map_mul,map_mul,map_mul,← rev,H.sym,← rev,v,rename_X,show flip 3=1 from rfl]
    unfold rev
    ring
  rw [r,show J * (xi * X 3 * shift T j) = xi * (X 3 * shift T j) * J by ring,
    R_col G H.vanJ] at e
  have l : J = center T J + rev (T.r 0) + T.r 0 := by rw [add_assoc,add_comm (rev _),← split_center]
  have p : M G (xi * X 1 * J * rev (shift T j)) = M G (xi * X 1 * T.r 0 * rev (shift T j)) := by
    rw [l,mul_add,add_mul,map_add,z,zero_add]
  have q : test G T j J + test G T j (center T J) =
      test G T j (T.r 0) + test G T j (rev (T.r 0)) := by
    unfold test
    rw [← map_add,← mul_add,center,← add_assoc J,CharTwo.add_self_eq_zero,zero_add,mul_add,map_add]
  rw [show J * (xi * X 3 * shift T j) = xi * (X 3 * shift T j) * J by ring,e,p,shift_zero,
    add_right_comm,← mul_assoc xi (X 3),← test,q]

end
end Harborth.EvenGrid.Inject.Division
end
