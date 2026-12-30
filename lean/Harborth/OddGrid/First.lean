import Mathlib.Combinatorics.Nullstellensatz
import Harborth.Count.Common.Path
import Harborth.OneGrid.Systems.Mask
import Harborth.OddGrid.TransferDivide

/-!
# Injectivity for an odd grid: First
Paper: Section `sec:odd`, Proposition `prop:inj`.
Parts: FirstDefs, FirstOp, FirstAtom, FirstDeriv, TransferPhi, TransferStrip, TransferInduct,
FirstExchange, FirstDivision, FirstInduction, FirstColumn, .... Last result: `alternation`.
-/

/-! ### FirstDefs -/
section
namespace Harborth.OddGrid.Slot.First
open Finset
noncomputable section
variable {a b : ℕ}

def shift (T : Tail a b) (j : ℕ) : Poly a b :=
  if j = 0 then T.r 0 else
  ∑ l ∈ Ico j (a+b+1), (l-1).choose (j-1) • (mono (l-j) l 0 0 * T.r l)

def DoneX (G : B1 a b 1) (S : System a b) : Prop :=
  eta ∣ S.J ∧ ∀ j, ∀ e ≤ a, ∀ g ≤ a, ∀ h ≤ b, ∀ i ≤ b,
    M G ((mono e i g h + mono g i e h) * (shift S.A j + shift S.B j)) = 0

def Goal : Prop := ∀ {a b}, 2 ≤ a → 2 ≤ b → ∀ G : B1 a b 1,
  ∀ S : System a b, Prepared G S → DoneX G S

@[simp] theorem shift_zero (T : Tail a b) : shift T 0 = T.r 0 := by simp [shift]

end
end Harborth.OddGrid.Slot.First
end

/-! ### FirstOp -/
section
namespace Harborth.OddGrid.Slot.First
open Harborth.Common (F weight weight_eq Velocity velocity)
open Harborth.Brackets
open Harborth.Tournaments (lagWt_eq_lagrangeWeight)
noncomputable section
variable {k : Type} [Field k] [CharP k 2] {a b e g : ℕ}

structure PairOp (z : O a → k) (e g : ℕ) where
  D : Velocity k
  E : Velocity k
  ev : ∀ p, D (z p) = weight z p * z p ^ (2*e)
  od : ∀ p, E (z p) = weight z p * z p ^ (2*g+1)

namespace PairOp
variable {z : O a → k} (L : PairOp z e g)

def op : k →+ k where
  toFun u := L.E (L.D u) + (if g = a then L.D u else 0)
  map_zero' := by simp
  map_add' := by intros; simp only [map_add]; split <;> abel

theorem constant (u w : k) (hd : L.D w = 0) (he : L.E w = 0) :
    L.op (u*w) = L.op u * w := by
  simp only [op,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Derivation.leibniz,hd,smul_eq_mul,mul_zero,zero_add]
  rw [he,mul_zero,add_zero]
  split <;> ring

theorem pair (hz : Function.Injective z) (he : e ≤ a) (hg : g ≤ a) (p q : O a) :
    L.op (weight z p * weight z q * z p) = (weight z p * weight z q * z p^e * z q^g)^2 := by
  have ev := L.ev
  have od := L.od
  simp_rw [weight_eq,lagWt_eq_lagrangeWeight] at ev od ⊢
  have first := d_even hz (by omega : 2*e ≤ 2*a+1) L.D ev p q 1
  simp only [one_pow,mul_one] at first
  change L.E (L.D _) + (if g = a then L.D _ else 0) = _
  rw [first,L.E.leibniz,d_sq,d_weight hz (by omega : 2*g+1 ≤ 2*a+1) L.E od,
    Nat.cast_add,Nat.cast_mul,CharP.cast_eq_zero k 2,Nat.cast_one,zero_mul,
    zero_add,Nat.add_sub_cancel,mul_comm 2 g,pow_mul]
  simp only [smul_eq_mul,show (g*2+1=2*a+1) ↔ (g=a) by omega]
  split <;> ring_nf
  simp [show (2:k) = 0 from CharTwo.two_eq_zero]

theorem dual {w : O b → k} (hw : Function.Injective w)
    (hd : ∀ i, L.D (w i) = 0) (he : ∀ i, L.E (w i) = 0)
    (p q : O b) (u v : k) :
    L.op (u * (weight w p * weight w q * w p) * v^2) =
      L.op u * (weight w p * weight w q * w p) * v^2 := by
  rw [L.constant _ _ (d_sq _ _) (d_sq _ _)]
  have h (D : Velocity k) (hD : ∀ i, D (w i) = 0) :
      D (weight w p * weight w q * w p) = 0 := by
    simp only [weight_eq,lagWt_eq_lagrangeWeight,D.leibniz,d_const hw D hD,hD,
      smul_zero,add_zero]
  rw [L.constant _ _ (h _ hd) (h _ he)]
end PairOp

theorem ops (a b e g h i : ℕ) :
    ∃ (L : PairOp (x (a:=a) (h:=b)) e g) (_ : PairOp (y (a:=a) (h:=b)) h i),
      (∀ q, L.D (y q) = 0) ∧ ∀ q, L.E (y q) = 0 := by
  let vx (n : ℕ) : T a b ⊕ T a b → K a b :=
    Sum.elim (Sum.elim (fun p => weight x p * x p ^ n) (fun _ => 0)) (fun _ => 0)
  let vy (n : ℕ) : T a b ⊕ T a b → K a b :=
    Sum.elim (Sum.elim (fun _ => 0) (fun q => weight y q * y q ^ n)) (fun _ => 0)
  obtain ⟨D,d⟩ := velocity (vx (2*e))
  obtain ⟨E,u⟩ := velocity (vx (2*g+1))
  obtain ⟨R,r⟩ := velocity (vy (2*h))
  obtain ⟨S,s⟩ := velocity (vy (2*i+1))
  exact ⟨⟨D,E,fun p => d (.inl (.inl p)),fun p => u (.inl (.inl p))⟩,
    ⟨R,S,fun q => r (.inl (.inr q)),fun q => s (.inl (.inr q))⟩,
    fun q => d (.inl (.inr q)),fun q => u (.inl (.inr q))⟩

end
end Harborth.OddGrid.Slot.First
end

/-! ### FirstAtom -/
section
namespace Harborth.OddGrid.Slot.First
open Harborth.Common (weight F)
open Finset Harborth.Brackets
noncomputable section
variable {a b e g h i : ℕ}

structure Operator (a b e g h i : ℕ) where
  L : PairOp (x (a:=a) (h:=b)) e g
  U : PairOp (y (a:=a) (h:=b)) i h
  yd : ∀ q, L.D (y q) = 0
  ye : ∀ q, L.E (y q) = 0
  le : e ≤ a
  lg : g ≤ a
  lh : h ≤ b
  li : i ≤ b

variable (V : Operator a b e g h i)
def Operator.act := V.U.op.comp V.L.op

theorem Operator.atom (p q : O a) (r s : O b) (u : K a b) :
    V.act ((weight x p * weight x q * x p) * (weight y r * weight y s * y r) * u^2) =
      ((weight x p * weight x q * x p^e * x q^g) *
       (weight y r * weight y s * y r^i * y s^h) * u)^2 := by
  rw [act,AddMonoidHom.comp_apply,V.L.dual yin V.yd V.ye,V.L.pair xin V.le V.lg,
    mul_comm (_^2),mul_assoc,← mul_pow,V.U.constant _ _ (d_sq _ _) (d_sq _ _),
    V.U.pair yin V.li V.lh]
  ring

def Binary (C : Kernel a b) := ∀ p q, C p q ^ 2 = C p q

theorem spoke_binary (G : B1 a b 1) : Binary (spoke G) := by
  intro p q
  have bit (z : F) : z^2 = z := (show ∀ z : F, z^2=z by decide) z
  simp only [spoke,Mixed.entry,CharTwo.add_sq,← map_pow,bit]

theorem col_binary (G : B1 a b 1) : Binary (col G) := by
  intro p q
  have bit (z : F) : z^2 = z := (show ∀ z : F, z^2=z by decide) z
  unfold col
  split <;> simp [rect,Mixed.entry,← map_pow,bit]

set_option maxHeartbeats 800000 in
theorem Operator.fold_atom {C : Kernel a b} (hc : Binary C) (A : Poly a b) (u v : Bool) :
    V.act (fold C (mono (if u then 0 else 1) (if v then 0 else 1)
       (if u then 1 else 0) (if v then 1 else 0) * A^2)) =
      (fold C (mono (if u then g else e) (if v then h else i)
       (if u then e else g) (if v then i else h) * A))^2 := by
  simp only [fold_apply,map_sum,CharTwo.sum_sq,at_mul,at_mono]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  have sq : atPair p q (A^2) = (atPair p q A)^2 := by rw [sq,at_mul,sq]
  rw [sq,← hc p q]
  let m := if u then q.1 else p.1
  let n := if u then p.1 else q.1
  let r := if v then q.2 else p.2
  let s := if v then p.2 else q.2
  apply Eq.trans _ ((V.atom m n r s (C p q * atPair p q A)).trans _)
  · congr 1
    cases u <;> cases v <;> simp [m,n,r,s,wt,mul_pow] <;> ac_rfl
  · rw [hc]
    cases u <;> cases v <;> simp [m,n,r,s,wt] <;> congr 1 <;> ac_rfl

end
end Harborth.OddGrid.Slot.First
end

/-! ### FirstDeriv -/
section
namespace Harborth.OddGrid.Slot.First
open MvPolynomial
noncomputable section
variable {a b e g h i : ℕ} {G : B1 a b 1}
variable (V : Operator a b e g h i)

theorem Operator.right (A B : Poly a b) :
    V.act (M G (xi * (mono 0 1 0 0 * A^2 + mono 0 0 0 1 * B^2))) =
    (M G ((mono e i g h + mono g i e h) * A + (mono e h g i + mono g h e i) * B))^2 := by
  have l : xi * (mono 0 1 0 0 * A^2 + mono 0 0 0 1 * B^2) =
      (mono 1 1 0 0 * A^2 + mono 0 1 1 0 * A^2) +
      (mono 1 0 0 1 * B^2 + mono 0 0 1 1 * B^2) := by
    simp [xi,mono]; ring
  rw [l]
  simp only [M,add_mul,map_add,CharTwo.add_sq]
  exact congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (V.fold_atom (spoke_binary G) A false false)
      (V.fold_atom (spoke_binary G) A true false))
    (congrArg₂ (· + ·) (V.fold_atom (spoke_binary G) B false true)
      (V.fold_atom (spoke_binary G) B true true))

theorem Operator.left (A : Poly a b) :
    V.act (fold (col G) (mono 0 1 1 0 * A^2)) =
    (fold (col G) (A * mono g (h+i) e 0))^2 := by
  refine (V.fold_atom (col_binary G) A true false).trans ?_
  congr 1
  simp only [fold_apply,at_mul,at_mono]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  unfold col
  split
  · next hq => rw [hq.1,pow_add]; simp; ring_nf; simp
  · simp

theorem mkOp (a b : ℕ) (le : e ≤ a) (lg : g ≤ a) (lh : h ≤ b) (li : i ≤ b) :
    Nonempty (Operator a b e g h i) := by
  obtain ⟨L,U,d,u⟩ := ops a b e g i h
  exact ⟨⟨L,U,d,u,le,lg,lh,li⟩⟩

theorem derivative {A B : Poly a b}
    (hs : M G (xi * (mono 0 1 0 0 * A^2 + mono 0 0 0 1 * B^2)) = 0) :
    ∀ e ≤ a, ∀ g ≤ a, ∀ h ≤ b, ∀ i ≤ b,
      M G ((mono e i g h + mono g i e h) * A + (mono e h g i + mono g h e i) * B) = 0 := by
  intro e le g lg h lh i li
  obtain ⟨W⟩ := mkOp a b le lg lh li
  have u := W.right (G:=G) A B
  rw [hs,map_zero] at u
  exact sq_eq_zero_iff.mp u.symm

theorem derivative_eq {A B J : Poly a b}
    (hs : fold (col G) (mono 0 1 1 0 * J^2) =
      M G (xi * (mono 0 1 0 0 * A^2 + mono 0 0 0 1 * B^2))) :
    ∀ e ≤ a, ∀ g ≤ a, ∀ h ≤ b, ∀ i ≤ b,
      fold (col G) (J * mono g (h+i) e 0) =
      M G ((mono e i g h + mono g i e h) * A + (mono e h g i + mono g h e i) * B) := by
  intro e le g lg h lh i li
  obtain ⟨W⟩ := mkOp a b le lg lh li
  have u := congrArg W.act hs
  rw [W.left,W.right] at u
  rw [← CharTwo.add_eq_zero,← sq_eq_zero_iff,CharTwo.add_sq,u,CharTwo.add_self_eq_zero]

end
end Harborth.OddGrid.Slot.First
end

/-! ### TransferPhi -/
section
namespace Harborth.OddGrid.Slot.Transfer
open MvPolynomial
noncomputable section
variable {a b : ℕ} {P Q : Pred} {f g : Poly a b}

open Index
variable {G : B1 a b 1} {S : System a b}
def phi (G : B1 a b 1) (S : System a b) (p : Index) :=
  M G (xi*S.r p.i * mono p.x p.y p.s p.t)

theorem zero_tail (T : Tail a b) (h : ∀ i, T.e i = 0) (i : ℕ) : T.r i = 0 := by
  obtain ⟨N,H⟩ := T.finite
  suffices ∀ j i, N ≤ i+j → T.r i = 0 from this N i (by omega)
  intro j
  induction j with
  | zero => exact fun i hi => H i (by omega)
  | succ j ih =>
    intro i hi
    rw [T.recurs i,h i,ih (i+1) (by omega),mul_zero,add_zero]

theorem basic (H : Lift G S ∨ Central G S) (i : ℕ) (h : f ∈ span a b (ordinary a b i)) :
    M G (wz * S.r i * f) = 0 := by
  unfold System.r
  rcases H with l|c
  · rw [mul_add,add_mul,map_add,l.vanA _ _ (span_mono (by
      unfold ordinary testA; intros; omega) h),l.vanB _ _ (span_mono (by
      unfold ordinary testB; intros; omega) h),add_zero]
  · rw [zero_tail S.B c.dimB i,add_zero,c.vanA _ _ h]

theorem adjacent (H : Lift G S ∨ Central G S) {i x y s t : ℕ}
    (h : ordinary a b i x y s t) :
    phi G S ⟨i,x,y+1,s,t⟩ = phi G S ⟨i,x,y,s,t+1⟩ := by
  apply CharTwo.add_eq_zero.mp
  unfold phi
  rw [← map_add]
  convert basic H i (mono_mem h) using 2
  simp only [mono,pow_succ,wz,xi]; ring

theorem relocate (H : Lift G S ∨ Central G S) {i x y s t u v : ℕ}
    (h : box a b i x y s t) (hu : u < b+i) (hv : v ≤ b) (he : y+t=u+v) :
    phi G S ⟨i,x,y,s,t⟩ = phi G S ⟨i,x,u,s,v⟩ := by
  have aux : ∀ d y t u v, box a b i x y s t → u < b+i → v ≤ b → y+t=u+v → y+d=u →
      phi G S ⟨i,x,y,s,t⟩ = phi G S ⟨i,x,u,s,v⟩ := by
    intro d; induction d with
    | zero => intro y t u v _ _ _ ht hy; rw [show y=u by omega,show t=v by omega]
    | succ d ih =>
      intro y t u v ht hu hv hn hy
      cases t with
      | zero => omega
      | succ t =>
        unfold box at ht
        exact (adjacent H (show ordinary a b i x y s t by unfold ordinary; omega)).symm.trans
          (ih (y+1) t u v (by unfold box; omega) hu hv (by omega) (by omega))
  rcases le_total y u with l|l
  · exact aux (u-y) y t u v h hu hv he (by omega)
  · unfold box at h
    exact (aux (y-u) u v y t (by unfold box; omega) (by omega) (by omega) he.symm (by omega)).symm

theorem advance (H : Lift G S ∨ Central G S) {i x y s t : ℕ}
    (h : box a b i x y s t) (hs : s+1 < a) (ht : t < b) :
    phi G S ⟨i,x,y,s,t⟩ = phi G S ⟨i+1,x,y,s+1,t+1⟩ := by
  have k : xi * e S i * mono x y s t ∈ span a b (fun _ _ s t => s < 2*a ∧ t < 2*b) := by
    have hx : (xi : Poly a b) ∈ span a b (fun _ _ s t => s ≤ 1 ∧ t = 0) := by
      rw [show (xi : Poly a b) = mono 1 0 0 0 + mono 0 0 1 0 by simp [xi,mono]]
      exact Submodule.add_mem _ (mono_mem (by decide)) (mono_mem (by decide))
    have m : xi * e S i ∈ span a b (fun _ _ s t => s ≤ a+1 ∧ t ≤ b) :=
      span_mul hx (e_mem H i) (by intros; omega)
    exact span_mul m (mono_mem (P:=fun _ _ r w => r+1 < a ∧ w < b) ⟨hs,ht⟩) (by intros; omega)
  simp only [phi]
  rw [recurs S i,mul_add,add_mul,map_add,free_target G k,zero_add]
  congr 1
  simp only [mono,v,pow_succ]; ring

theorem next_test (hb : 2 ≤ b) (H : Lift G S ∨ Central G S) {p : Index} (hp : p.ok a b)
    (hs : p.s+1 < a) :
    ∃ q : Index, q.ok a b ∧ q.i = p.i+1 ∧ q.n = p.n+1 ∧ q.D a = p.D a ∧
      phi G S p = phi G S q := by
  obtain ⟨i,x,y,s,t⟩ := p
  simp only [ok,box] at hp
  simp only at hs
  let w := min t (b-1)
  let z := y+t-w
  refine ⟨⟨i+1,x,z,s+1,w+1⟩,?_,rfl,?_,?_,?_⟩
  · simp only [ok,box,z,w]; omega
  · simp only [n,z,w]; omega
  · simp only [D]; omega
  · exact (relocate H hp (u:=z) (v:=w) (by unfold z w; omega)
      (by unfold w; omega) (by unfold z w; omega)).trans
        (advance H (by unfold box z w; omega) hs (by unfold w; omega))

end
end Harborth.OddGrid.Slot.Transfer
end

/-! ### TransferStrip -/
section
namespace Harborth.OddGrid.Slot.Transfer
open MvPolynomial
noncomputable section
variable {a b : ℕ} {P Q : Pred} {f g : Poly a b}

open Index Finset First
variable {G : B1 a b 1} {S : System a b}

def delta (e g y t : ℕ) : Poly a b := mono e y g t + mono g y e t

theorem delta_step (e g y t : ℕ) :
    (delta (e+1) g y t : Poly a b) =
      xi * mono g y e t + mono 1 0 0 0 * delta e g y t := by
  simp [delta,mono,pow_succ,xi]
  ring_nf
  simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]

theorem delta_kill {i e g y t u v : ℕ} (he : g ≤ e)
    (h : ∀ x s, x+s+1 = e+g+u → s < e → u ≤ x → g ≤ s →
      phi G S ⟨i,x,y+v,s,t⟩ = 0) :
    M G (delta e g y t * (mono u v 0 0 * S.r i)) = 0 := by
  induction e,he using Nat.le_induction generalizing u with
  | base => simp [delta,CharTwo.add_self_eq_zero]
  | succ e he ih =>
    rw [delta_step,add_mul,map_add]
    have k := ih (u:=u+1) (by intros; apply h <;> omega)
    have l := h (g+u) e (by omega) (by omega) (by omega) (by omega)
    simp only [phi] at l
    convert congrArg₂ (· + ·) l k using 2
    · congr 1
      simp [mono,pow_add]; ring
    · congr 1
      simp [mono,pow_add]; ring
    · simp

theorem delta_peel {i e g y t u v : ℕ} (he : g ≤ e)
    (h : ∀ x s, x+s = e+g+u → s < e → u < x → g ≤ s →
      phi G S ⟨i,x,y+v,s,t⟩ = 0)
    (z : M G (delta (e+1) g y t * (mono u v 0 0 * S.r i)) = 0) :
    phi G S ⟨i,g+u,y+v,e,t⟩ = 0 := by
  have k := delta_kill (G:=G) (S:=S) (i:=i) (y:=y) (t:=t) (u:=u+1) (v:=v) he
    (by intros; apply h <;> omega)
  rw [delta_step,add_mul,map_add,show mono 1 0 0 0 * delta e g y t *
    (mono u v 0 0 * S.r i) = delta e g y t * (mono (u+1) v 0 0 * S.r i) by
      simp [mono,pow_add]; ring,k,add_zero] at z
  simp only [phi]
  convert z using 2
  simp [mono,pow_add]; ring

theorem shift_diag (H : DoneX G S) {i g y t : ℕ} (hi : i < a+b+1)
    (hg : g ≤ a) (hy : y ≤ b) (ht : t ≤ b)
    (kill : ∀ l, i < l → l < a+b+1 →
      M G (delta a g y t * (mono (l-i) l 0 0 * S.r l)) = 0) :
    M G (delta a g y t * (mono 0 i 0 0 * S.r i)) = 0 := by
  have h := H.2 i a le_rfl g hg t ht y hy
  change M G (delta a g y t * _) = 0 at h
  by_cases iz : i=0
  · subst i
    rw [shift_zero,shift_zero] at h
    simpa only [show (mono 0 0 0 0 : Poly a b) = 1 by simp [mono],one_mul,System.r] using h
  simp only [shift,if_neg iz,← sum_add_distrib,← smul_add,← mul_add,
    mul_sum,map_sum,mul_smul_comm,map_nsmul] at h
  rw [sum_eq_single i] at h
  · simpa [System.r] using h
  · intro l hl ne
    obtain ⟨r,u⟩ := mem_Ico.mp hl
    rw [← System.r,kill l (by omega) u]; simp
  · intro no
    exact (no (mem_Ico.mpr ⟨le_rfl,hi⟩)).elim

end
end Harborth.OddGrid.Slot.Transfer
end

/-! ### TransferInduct -/
section
namespace Harborth.OddGrid.Slot.Transfer
open MvPolynomial
noncomputable section
variable {a b : ℕ} {P Q : Pred} {f g : Poly a b}

open Index First
variable {G : B1 a b 1} {S : System a b}

/-- The part of 9.2 which remains after 9.3 cancels deficit one. -/
def high (a b i u v : ℕ) (q : Index) : Prop :=
  q.ok a b ∧ 2 ≤ q.D a ∧ 2*i ≤ q.D a + 2*u + 1 ∧ 2*v ≤ q.n ∧
  (v+1 = i → q.i ≤ q.n ∨ (q.i = q.n+1 ∧ 2*i ≤ q.i+1))

def Square (G : B1 a b 1) (S : System a b) : Prop :=
  ∀ i u v : ℕ, 2 ≤ i → u < i → 0 < v → v < i →
    (∀ q, high a b i u v q → phi G S q = 0) →
    ∀ g < a, ∀ y ≤ b, ∀ t ≤ b,
    M G (delta a g y t * (mono u v 0 0 * S.r i)) = 0

theorem peel_row {p : Index} {N g y t u v : ℕ} (H : Lift G S ∨ Central G S)
    (hp : p.ok a b) (hs : p.s+1 = a)
    (ih : ∀ q, q.ok a b → Prior a N p q → phi G S q = 0)
    (hu : u ≤ p.i) (hg : g < a) (hx : g+u = p.x) (hy : y+v < b+p.i)
    (ht : t ≤ b) (hn : y+v+t = p.n)
    (z : M G (delta a g y t * (mono u v 0 0 * S.r p.i)) = 0) :
    phi G S p = 0 := by
  have hp' := hp
  unfold ok box at hp'
  unfold n at hn
  have k := delta_peel (G:=G) (S:=S) (i:=p.i) (e:=p.s) (g:=g) (y:=y) (t:=t)
    (u:=u) (v:=v) (by omega) (by
      intro x s sum sm ux gs
      apply ih
      · simp only [ok,box]; omega
      · refine prior_row rfl ?_ ?_ sm
        · exact hn
        · simp only [D]; omega)
    (by rw [hs]; exact z)
  rw [hx] at k
  exact (relocate H (i:=p.i) (x:=p.x) (s:=p.s) (y:=p.y) (t:=p.t) hp hy ht hn.symm).trans k

theorem case_diag {p : Index} {N : ℕ} (H : Lift G S ∨ Central G S)
    (h : DoneX G S) (hp : p.ok a b) (hs : p.s+1 = a)
    (small : p.i < a+b+1) (hx : p.x < a) (hn : p.i ≤ p.n)
    (ih : ∀ q, q.ok a b → Prior a N p q → phi G S q = 0) :
    phi G S p = 0 := by
  let y := min (b-1) (p.n-p.i)
  let t := p.n-p.i-y
  have hp' := hp
  unfold ok box at hp'
  unfold n at hn
  have hy : y < b := by unfold y n; omega
  have ht : t ≤ b := by unfold t y n; omega
  have hz : y+p.i+t = p.n := by unfold t y n; omega
  apply peel_row H hp hs ih (Nat.zero_le _) hx (Nat.add_zero _) (by omega) ht hz
  apply shift_diag h small hx.le hy.le ht
  intro l hi _
  apply delta_kill hx.le
  intro x s sum sm ux gs
  apply ih
  · simp only [ok,box]; unfold n at hz; omega
  · apply prior_diag (by exact hn) hi.le
    · simp only [n]; unfold n at hz; omega
    · simp only [D]; omega
    · simp only; omega

theorem prior_high {a b N : ℕ} {p q : Index} (hp : p.ok a b)
    (hs : p.s+1 = a) (large : ¬ (p.x < a ∧ p.i ≤ p.n))
    (hN : p.i < N) (hq : high a b p.i (p.x-(a-1)) (min (p.i-1) p.n) q) :
    Prior a N p q := by
  obtain ⟨_,d,m,y,u⟩ := hq
  unfold ok box at hp
  have pn : 1 ≤ p.n := hp.2.2.2.2.2.2
  have dp : p.D a = a+p.i-1-p.x := by unfold D; omega
  by_cases i : p.i ≤ p.n+1
  · specialize u (by omega)
    have j : q.i ≤ q.n+1 := by omega
    unfold Prior Index.stage Index.rank
    simp only [if_pos i,if_pos j]
    right
    refine ⟨trivial,Or.inl ?_⟩
    unfold weight
    split_ifs <;> omega
  · left
    unfold Index.stage
    rw [if_neg i]
    split <;> omega

theorem case_square {p : Index} {N : ℕ} (H : Lift G S ∨ Central G S)
    (sq : Square G S) (hp : p.ok a b) (hs : p.s+1 = a)
    (large : ¬ (p.x < a ∧ p.i ≤ p.n)) (hN : p.i < N)
    (ih : ∀ q, q.ok a b → Prior a N p q → phi G S q = 0) :
    phi G S p = 0 := by
  let u := p.x-(a-1)
  let v := min (p.i-1) p.n
  let g := min p.x (a-1)
  let y := min b (p.n-v)
  let t := p.n-v-y
  have hp' := hp
  unfold ok box at hp'
  have pn : 1 ≤ p.n ∧ p.n+2 ≤ 2*b+p.i := by unfold n; omega
  have hi : 2 ≤ p.i := by omega
  have hu : u < p.i := by unfold u; omega
  have hv : 0 < v ∧ v < p.i := by unfold v; omega
  have hg : g < a := by unfold g; omega
  have hy : y ≤ b := min_le_left _ _
  have ht : t ≤ b := by unfold t y v; omega
  have e : y+v+t = p.n := by unfold t y v; omega
  apply peel_row H hp hs ih hu.le hg (by unfold g u; omega) (by omega) ht e
  exact sq _ _ _ hi hu hv.1 hv.2 (fun q hq =>
    ih q hq.1 (prior_high hp hs large hN hq)) g hg y hy t ht

theorem positive (hb : 2 ≤ b) (H : Lift G S ∨ Central G S)
    (h : DoneX G S) (sq : Square G S) : PositiveX G S := by
  intro i x y s t hm
  by_contra nz
  let V := fun p : Index => p.ok a b ∧ phi G S p ≠ 0
  have small : ∀ p, V p → p.i < a+b+1 ∧ p.s < a := by
    intro p hp
    refine ⟨?_,hp.1.2.1⟩
    by_contra! big
    have z : S.r p.i = 0 := by
      by_contra ne
      obtain ⟨m,hm⟩ := support_nonempty.mpr ne
      have h := span_iff.mp (r_mem H p.i) m hm
      unfold shape at h; omega
    exact hp.2 (by simp [phi,z])
  obtain ⟨p,⟨hp,np⟩,top⟩ := Index.top (V:=V) ⟨⟨i,x,y,s,t⟩,hm,nz⟩ a (a+b+1) small
  obtain ⟨lt,ps⟩ := small p ⟨hp,np⟩
  have ih : ∀ q, q.ok a b → Prior a (a+b+1) p q → phi G S q = 0 :=
    fun q k r => by_contra fun nq => top q r ⟨k,nq⟩
  apply np
  by_cases hs : p.s+1 < a
  · obtain ⟨q,hq,hi,hn,hd,e⟩ := next_test hb H hp hs
    exact e.trans (ih q hq (prior_shift lt hi hn hd))
  by_cases diag : p.x < a ∧ p.i ≤ p.n
  · exact case_diag H h hp (by omega) lt diag.1 diag.2 ih
  exact case_square H sq hp (by omega) diag lt ih

end
end Harborth.OddGrid.Slot.Transfer
end

/-! ### FirstExchange -/
section
namespace Harborth.OddGrid.Slot.First
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {S : System a b} {A B : Poly a b}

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

def Basic (G : B1 a b 1) (B : Poly a b) : Prop :=
  ∀ x y s t, x<a → y<b → s<a → t<b → M G (wz * B * mono x y s t) = 0

theorem basic_B (H : Lift G S ∨ Central G S) {l u v : ℕ} (hu : u ≤ l) (hv : v ≤ l) :
    Basic G (mono u v 0 0 * S.B.r l) := by
  intro x y s t hx hy hs ht
  rcases H with L|C
  · rw [show wz * (mono u v 0 0 * S.B.r l) * mono x y s t =
        wz * S.B.r l * (mono u v 0 0 * mono x y s t) by ac_rfl,mono_mul]
    exact L.vanB _ _ (mono_mem (by unfold testB; omega))
  · simp [Transfer.zero_tail S.B C.dimB l]

theorem basic_shift_B (H : Lift G S ∨ Central G S) (j : ℕ) : Basic G (shift S.B j) := by
  intro x y s t hx hy hs ht
  by_cases z : j = 0
  · simpa [z,mono] using basic_B H (l:=0) (u:=0) (v:=0) le_rfl le_rfl x y s t hx hy hs ht
  simp only [shift,if_neg z,mul_sum,sum_mul,map_sum,mul_smul_comm,smul_mul_assoc,map_nsmul]
  apply sum_eq_zero
  intro l _
  rw [basic_B H (Nat.sub_le l j) le_rfl x y s t hx hy hs ht,nsmul_zero]

set_option maxHeartbeats 800000 in
theorem exchange (hb : Basic G B) {e g h i : ℕ} (he : e ≤ a) (hg : g ≤ a)
    (hh : h ≤ b) (hi : i ≤ b) :
    M G ((mono e i g h + mono g i e h) * A + (mono e h g i + mono g h e i) * B) =
    M G ((mono e i g h + mono g i e h) * (A+B)) := by
  rw [mul_add,map_add,map_add]
  congr 1
  apply swap_pair (fun y t => M G ((mono e y g t + mono g y e t) * B)) _ hh hi
  intro y t hy ht
  apply CharTwo.add_eq_zero.mp
  rw [← map_add]
  have r := swap_pair (fun x s => M G ((mono x (y+1) s t + mono x y s (t+1)) * B))
    (n:=a) (by
      intro x s hx hs
      apply CharTwo.add_eq_zero.mp
      rw [← map_add]
      convert hb x y s t hx hy hs ht using 2
      simp only [wz,mono,pow_succ]; ring) he hg
  have z := CharTwo.add_eq_zero.mpr r
  rw [← map_add] at z
  apply Eq.trans _ z
  congr 1
  ring

theorem derivative_zero (hs : M G (xi * (mono 0 1 0 0 * A^2 + mono 0 0 0 1 * B^2)) = 0)
    (hb : Basic G B) :
    ∀ e ≤ a, ∀ g ≤ a, ∀ h ≤ b, ∀ i ≤ b,
      M G ((mono e i g h + mono g i e h) * (A+B)) = 0 := by
  intro e he g hg h hh i hi
  rw [← exchange hb he hg hh hi,derivative hs e he g hg h hh i hi]

theorem start_of_square (H : Lift G S ∨ Central G S)
    (hs : fold (col G) (X 2 * X 1 * S.J^2) =
      M G (xi * X 1 * (S.A.r 0)^2 + xi * X 3 * (S.B.r 0)^2)) : StartX G S := by
  have u : fold (col G) (mono 0 1 1 0 * S.J^2) =
      M G (xi * (mono 0 1 0 0 * (S.A.r 0)^2 + mono 0 0 0 1 * (S.B.r 0)^2)) := by
    simp only [mono,pow_one,pow_zero,one_mul,mul_one,mul_add,← mul_assoc]
    rw [mul_comm (X 1) (X 2)]
    exact hs
  intro e he g hg h hh i hi
  exact (derivative_eq u e he g hg h hh i hi).trans
    (exchange (by simpa using basic_shift_B H 0) he hg hh hi)

end
end Harborth.OddGrid.Slot.First
end

/-! ### FirstDivision -/
section
namespace Harborth.OddGrid.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b j : ℕ} {G : B1 a b 1} {S : System a b} {f : Poly a b}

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

theorem px_rho (f : Poly a b) : px 0 (rho f) = px 0 f := by
  induction f using by_mono with
  | h => rw [rho_mono]; simp [px,onMono_apply,add_comm]
  | z => simp
  | add _ _ i j => simp only [map_add,i,j]
  | scale _ _ i => simp only [map_smul,i]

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

theorem col_py (G : B1 a b 1) (f g : Poly a b) :
    fold (col G) (py 0 f * g) = fold (col G) (f * g) := by
  obtain ⟨u,hu⟩ := py_dvd f
  apply CharTwo.add_eq_zero.mp
  rw [add_comm,← map_add,← add_mul,hu,fold_apply]
  refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
  unfold col
  split
  · next h => simp [atPair,eta,h.1,CharTwo.add_self_eq_zero]
  · simp

def bounds (a b j : ℕ) : Pred := fun x y s t =>
  x+s+j < 2*a ∧ y < 2*b ∧ t = 0

theorem initial_bound (H : Lift G S ∨ Central G S) :
    py 0 S.J ∈ span a b (bounds a b 0) := by
  have m := r_mem H 0
  have n : S.J ∈ span a b (fun x y s t => x+s < 2*a ∧ y+t < 2*b) :=
    Submodule.add_mem _ (span_mono (by unfold shape; intros; omega) m)
      (span_rev m (by unfold shape; intros; omega))
  apply span_map (py 0) n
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

end
end Harborth.OddGrid.Slot.First
end

/-! ### FirstInduction -/
section
namespace Harborth.OddGrid.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {S : System a b}

def line (H : Lift G S ∨ Central G S) :
    (j : ℕ) → ↥(span a b (bounds a b j))
  | 0 => ⟨py 0 S.J,initial_bound H⟩
  | j+1 => ⟨(divide_bound (line H j).property).choose,
    (divide_bound (line H j).property).choose_spec.1⟩

def term (H : Lift G S ∨ Central G S) (j : ℕ) : Poly a b := (OddGrid.Slot.First.line H j).val

theorem term_zero (H : Lift G S ∨ Central G S) : term H 0 = py 0 S.J := by rw [term,OddGrid.Slot.First.line]

theorem term_succ (H : Lift G S ∨ Central G S) (j : ℕ) :
    term H j + px 0 (term H j) = xi * term H (j+1) := by
  unfold term
  rw [OddGrid.Slot.First.line]
  exact (divide_bound (OddGrid.Slot.First.line H j).property).choose_spec.2

def moment (H : Lift G S ∨ Central G S) (j : ℕ) : Prop :=
  ∀ e ≤ a, ∀ g ≤ a, ∀ h ≤ b, ∀ i ≤ b,
    fold (col G) (term H j * mono g (h+i) e 0) =
    M G ((mono e i g h + mono g i e h) * (shift S.A j + shift S.B j))

structure Valid (H : Lift G S ∨ Central G S) (j : ℕ) : Prop where
  symm : rho (term H j) = term H j
  diag : px 0 (term H j) = 0
  tests : moment H j

theorem Valid.eq {H : Lift G S ∨ Central G S} {j : ℕ} (v : Valid H j) :
    term H j = xi * term H (j+1) := by simpa only [v.diag,add_zero] using term_succ H j

theorem Valid.next_symm {H : Lift G S ∨ Central G S} {j : ℕ} (v : Valid H j) :
    rho (term H (j+1)) = term H (j+1) := by
  apply mul_left_cancel₀ (show (xi : Poly a b) ≠ 0 from left_ne_zero_of_mul wz_ne)
  rw [← rho_xi (a:=a) (b:=b)] -- both factors agree
  rw [← map_mul,rho_xi,← v.eq,v.symm]

theorem base (P : Prepared G S) : Valid P.kind 0 := by
  constructor
  · rw [term_zero,System.J,map_add,py_rev,map_add,rho_rho,add_comm]
  · rw [term_zero,System.J,map_add,py_rev,map_add,px_rho,CharTwo.add_self_eq_zero]
  · intro e he g hg h hh i hi
    rw [term_zero,col_py,shift_zero,shift_zero]
    exact P.startX e he g hg h hh i hi

def Alternation (H : Lift G S ∨ Central G S) : Prop :=
  ∀ j, Valid H j → px 0 (term H (j+1)) = 0

def Square (H : Lift G S ∨ Central G S) (j : ℕ) : Prop :=
  fold (col G) (mono 0 1 1 0 * (term H j)^2) =
    M G (xi * (mono 0 1 0 0 * (shift S.A j)^2 + mono 0 0 0 1 * (shift S.B j)^2))

def Squares (H : Lift G S ∨ Central G S) : Prop :=
  ∀ j, (∀ r ≤ j, Valid H r) → px 0 (term H (j+1)) = 0 → OddGrid.Slot.First.Square H (j+1)

theorem all_valid (P : Prepared G S) (d : Alternation P.kind) (s : Squares P.kind) :
    ∀ j, Valid P.kind j := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    cases j with
    | zero => exact base P
    | succ j =>
      have v := ih j (by omega)
      have m := d j v
      refine ⟨v.next_symm,m,?_⟩
      intro e he g hg h hh i hi
      rw [derivative_eq (s j (fun r hr => ih r (by omega)) m) e he g hg h hh i hi,
        exchange (basic_shift_B P.kind _) he hg hh hi]

theorem conclude (P : Prepared G S) (d : Alternation P.kind) (s : Squares P.kind) :
    DoneX G S := by
  have v := all_valid P d s
  have nz : ∀ j, term P.kind j = 0 := by
    suffices ∀ n j, 2*a ≤ j+n → term P.kind j = 0 from fun j => this (2*a) j (by omega)
    intro n
    induction n with
    | zero =>
      intro j hj
      have m : term P.kind j ∈ span a b (bounds a b j) := (OddGrid.Slot.First.line P.kind j).property
      by_contra z
      obtain ⟨u,hu⟩ := support_nonempty.mpr z
      have := span_iff.mp m _ hu
      unfold bounds at this; omega
    | succ n ih =>
      intro j hj
      rw [(v j).eq,ih (j+1) (by omega),mul_zero]
  constructor
  · have h := py_dvd S.J
    rw [← term_zero P.kind,nz,add_zero] at h
    exact h
  · intro j e he g hg h hh i hi
    rw [← (v j).tests e he g hg h hh i hi,nz,zero_mul,map_zero]

end
end Harborth.OddGrid.Slot.First
end

/-! ### FirstColumn -/
section
namespace Harborth.OddGrid.Slot.First
open MvPolynomial Finset Transfer
open Harborth.Common (weight F)
open Harborth.Common.Ordered (weight_nonzero)
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {f g : Poly a b}

theorem col_adj (G : B1 a b 1) :
    col G + (fun p q => col G q p) = deltaY + diagK := by
  funext p q
  by_cases h : p.2 = q.2
  · by_cases k : p.1 = q.1
    · obtain rfl := Prod.ext k h
      simp [col,deltaY,diagK,CharTwo.add_self_eq_zero]
    have n := ne_of_apply_ne Prod.fst k
    have u := G.adj (.inl p) (.inl q) (by simp [n]) (by
      simp [Independent,ends,h])
    simp [col,rect,Mixed.entry,h,k,Ne.symm k,n,deltaY,diagK,← map_add,u]
  · simp [col,h,Ne.symm h,deltaY,diagK,ne_of_apply_ne Prod.snd h]

theorem col_rho (G : B1 a b 1) (f : Poly a b) :
    fold (col G) (rho f) = fold (fun p q => col G q p) f := by
  rw [fold_rev (col G) f]
  have e (u : Poly a b) : fold (col G) (py 0 u) = fold (col G) u := by
    simpa using col_py G u 1
  rw [← e,← e (OddGrid.rev f),py_rev]
  have h : py 0 (rho f) = rho (py 0 f) := by
    induction f using by_mono with
    | h => rw [rho_mono]; simp only [py,onMono_apply,rho_mono]
    | z => simp
    | add _ _ i j => simp only [map_add,i,j]
    | scale _ _ i => simp only [map_smul,i]
  rw [h]

def small (a : ℕ) : Pred := fun x _ s _ => x+s < 4*a

theorem col_sum (G : B1 a b 1) (h : f ∈ span a b (small a)) :
    fold (col G) f + fold (col G) (rho f) = fold diagK f := by
  have z : fold deltaY f = 0 := by
    apply fold_span h
    intro x y s t m
    unfold small at m
    by_cases k : x < 2*a
    · exact freeX _ k (by intros; rfl)
    exact freeS _ (by omega) (by intros; rfl)
  rw [col_rho,← fold_add,col_adj,fold_add,z,zero_add]

theorem col_symm (G : B1 a b 1) (h : f*g ∈ span a b (small a))
    (d : xi ∣ f) (s : rho f = f) :
    fold (col G) (f*g) = fold (col G) (f*rho g) := by
  have u := col_sum G h
  rw [map_mul rho,s,Slot.diag_zero (dvd_mul_of_dvd_left d _),CharTwo.add_eq_zero] at u
  exact u

theorem powers {k : Type} [Field k] [CharP k 2] {n : ℕ} {z : O n → k}
    (hz : Function.Injective z) (u : O n → k)
    (h : ∀ i ≤ 2*n, ∑ q, z q^i * u q = 0) : ∀ q, u q = 0 := by
  have v := (Common.scalar_test hz (fun q => u q / weight z q) (h:=0) (by omega)).mp
    (by
      intro i hi
      rw [← h i (by simpa [O] using hi)]
      apply sum_congr rfl
      intro q _
      have := weight_nonzero hz q
      field_simp)
  obtain ⟨P,⟨d,e⟩,_⟩ := v
  have eq : P = 0 := by
    apply Polynomial.degree_eq_bot.mp
    simpa using d
  intro q
  have m := e q
  rw [eq,Polynomial.eval_zero,eq_comm,div_eq_zero_iff] at m
  exact m.resolve_right (weight_nonzero hz q)

theorem col_extend (G : B1 a b 1) (f : Poly a b)
    (h : ∀ i ≤ 2*b, fold (col G) (f * OddGrid.Slot.mono 0 i 0 0) = 0)
    (j : ℕ) : fold (col G) (f * OddGrid.Slot.mono 0 j 0 0) = 0 := by
  let u (q : O b) := ∑ p : O a, ∑ r : Grid a b,
    wt (p,q) * wt r * col G (p,q) r * atPair (p,q) r f
  have v (i : ℕ) : fold (col G) (f * OddGrid.Slot.mono 0 i 0 0) = ∑ q, y q^i * u q := by
    rw [fold_apply,Fintype.sum_prod_type,sum_comm]
    simp only [u,mul_sum,at_mul,at_mono,pow_zero,one_mul,mul_one]
    refine sum_congr rfl fun q _ => sum_congr rfl fun p _ => sum_congr rfl fun r _ => ?_
    ring
  have z := powers yin u (by intro i hi; rw [← v,h i hi])
  simp [v,z]

end
end Harborth.OddGrid.Slot.First
end

/-! ### FirstSymm -/
section
namespace Harborth.OddGrid.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b j : ℕ} {G : B1 a b 1} {S : System a b}
variable {f g : Poly a b} {H : Lift G S ∨ Central G S}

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

def under (a : ℕ) : Pred := fun x _ s t => x+s ≤ 2*a ∧ t=0

theorem lower_mem {P : Pred} (h : f ∈ span a b P) : lower f ∈ span a b P := by
  apply span_map _ h
  intro x y s t m
  rw [lower,onMono_apply]
  split
  · exact mono_mem m
  exact Submodule.zero_mem _

theorem Valid.equal_zero (v : Valid H j) (h : f ∈ span a b (under a)) :
    fold (col G) (term H j * equal f) = 0 := by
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
      rw [show min i b + (i-b) = i by omega,CharTwo.add_self_eq_zero,zero_mul,map_zero] at u
      simpa only [mul_assoc,mono_mul,Nat.add_zero,Nat.zero_add] using u
    · simp
  | zero => simp
  | add _ _ _ _ i k => rw [map_add,mul_add,map_add,i,k,zero_add]
  | smul _ _ _ i => rw [map_smul,mul_smul_comm,map_smul,i,smul_zero]

theorem Valid.symmetric_vanish (v : Valid H j) (h : f ∈ span a b (under a)) (s : rho f = f) :
    fold (col G) (term H j * f) = 0 := by
  have m : term H j * lower f ∈ span a b (small a) :=
    span_mul (OddGrid.Slot.First.line H j).property (lower_mem h) (by unfold bounds under small; intros; omega)
  have u := col_symm G m (show xi ∣ term H j from ⟨_,v.eq⟩) v.symm
  conv_lhs => enter [2,2]; rw [split_polynomial f,s]
  rw [mul_add,mul_add,map_add,map_add,v.equal_zero h,u,CharTwo.add_self_eq_zero,zero_add]

set_option maxHeartbeats 800000 in
theorem Valid.diagonal_moment (v : Valid H j) (i : ℕ) :
    fold diagK (X 0 * mono 0 i 0 0 * (term H (j+1))^2) = 0 := by
  let Y : Poly a b := mono 0 i 0 0
  let K' := term H (j+1)
  have hK : K' ∈ span a b (bounds a b (j+1)) := (OddGrid.Slot.First.line H (j+1)).property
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
      (span_mul (R:=fun x _ s _ => x+s+2 < 4*a) hK hK (by unfold bounds; intros; omega))
    unfold small; intros; omega
  rw [← col_sum G m,← map_add,map_mul rho,map_mul rho,map_pow rho,rY,rK,
    show rho (X 0 : Poly a b) = X 2 by simp [rho,rename_X],← add_mul,← add_mul]
  rw [v.eq] at z
  convert z using 2
  unfold xi K' Y
  ring

end
end Harborth.OddGrid.Slot.First
end

/-! ### FirstAlternation -/
section
namespace Harborth.OddGrid.Slot.First
open MvPolynomial Finset Transfer
open Harborth.Common (weight velocity)
open Harborth.Common.Ordered (weight_nonzero)
noncomputable section
variable {a b j : ℕ} {G : B1 a b 1} {S : System a b}
variable {f : Poly a b} {H : Lift G S ∨ Central G S}

theorem prod_deriv {k : Type} [Field k] [CharP k 2] (D : Common.Velocity k) (x u : k) :
    D (x * u^2) = u^2 * D x := by
  rw [D.leibniz,Brackets.d_sq,smul_zero,zero_add,smul_eq_mul]

theorem separate_x (u : O a → K a b) (h : ∑ p, x p * (u p)^2 = 0) (i : O a) : u i = 0 := by
  let v : T a b ⊕ T a b → K a b := fun t => if t = .inl (.inl i) then 1 else 0
  obtain ⟨D,d⟩ := velocity v
  have e (p : O a) : D (x p) = if p=i then 1 else 0 := by
    have r := d (.inl (.inl p))
    simp only [v,Sum.inl.injEq] at r
    exact r
  have r := congrArg D h
  simp only [map_sum,prod_deriv,e,mul_zero,mul_ite,
    mul_one,sum_ite_eq',mem_univ,if_true,map_zero] at r
  exact sq_eq_zero_iff.mp r

theorem diagonal_samples (h : ∀ i, fold diagK (X 0 * OddGrid.Slot.mono 0 i 0 0 * f^2) = 0)
    (p : O a) (q : O b) : atPair (p,q) (p,q) f = 0 := by
  let u (q : O b) (p : O a) := wt (p,q) * atPair (p,q) (p,q) f
  have d := powers (yin (a:=a) (h:=b)) (fun q => ∑ p, x p * (u q p)^2)
    (by
      intro i _
      rw [← h i,fold_apply,Fintype.sum_prod_type]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun q _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_eq_single (p,q)]
      · have l : atPair (p,q) (p,q) (X 0) = x p := by simp [atPair]
        simp only [sq,at_mul,at_mono,l,diagK,if_true,u,pow_zero,one_mul,mul_one]
        ring
      · intro r _ ne
        simp [diagK,Ne.symm ne]
      · simp)
  exact (mul_eq_zero.mp (separate_x _ (d q) p)).resolve_left
    (mul_ne_zero (weight_nonzero xin _) (weight_nonzero yin _))

theorem interpolate_diag (h : f ∈ span a b (bounds a b j))
    (z : ∀ p q, atPair (p,q) (p,q) f = 0) : px 0 f = 0 := by
  classical
  have h' : px 0 f ∈ span a b (fun x y s t => x ≤ 2*a ∧ y ≤ 2*b ∧ s=0 ∧ t=0) := by
    apply span_map (px 0) h
    intro x y s t m
    rw [px,onMono_apply]; apply mono_mem; unfold bounds at m; omega
  let D : Fin 4 → Finset (K a b) := ![univ.image x,univ.image y,{0},{0}]
  apply eq_zero_of_eval_zero_at_prod_finset _ D
  · have bound : ∀ i : Fin 4, degreeOf i (px 0 f) ≤ ![2*a,2*b,0,0] i := by
      intro i
      apply degreeOf_le_iff.mpr
      intro m hm
      obtain ⟨u,v,w,l⟩ := span_iff.mp h' m hm
      fin_cases i <;> simp [u,v,w,l]
    intro i
    apply lt_of_le_of_lt (bound i)
    fin_cases i <;> simp [D,card_image_of_injective _ xin,card_image_of_injective _ yin,O]
  · intro t ht
    obtain ⟨p,_,hp⟩ := mem_image.mp (show t 0 ∈ univ.image x from ht 0)
    obtain ⟨q,_,hq⟩ := mem_image.mp (show t 1 ∈ univ.image y from ht 1)
    rw [← z p q,← aeval_eq_eval]
    clear z h'
    induction h using Submodule.span_induction with
    | mem f m =>
      obtain ⟨i,k,l,r,m,rfl⟩ := m
      rw [px,onMono_apply,at_mono,m.2.2]
      simp [OddGrid.Slot.mono,pow_add,← hp,← hq]; ring
    | zero => simp
    | add _ _ _ _ i k => rw [map_add,map_add,map_add,i,k]
    | smul _ _ _ i => rw [map_smul,map_smul,map_smul,i]

theorem alternation (H : Lift G S ∨ Central G S) : Alternation H := by
  intro j v
  exact interpolate_diag (OddGrid.Slot.First.line H (j+1)).property (diagonal_samples v.diagonal_moment)

end
end Harborth.OddGrid.Slot.First
end
