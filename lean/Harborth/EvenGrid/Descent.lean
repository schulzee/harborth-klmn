import Harborth.OneGrid.EvenSpace.Free
import Harborth.EvenGrid.Division
import Harborth.EvenGrid.End
import Harborth.EvenGrid.Final
import Harborth.OneGrid.EvenSpace.Api
import Harborth.EvenGrid.Exchange

/-!
# Injectivity for an even grid: Descent
Paper: Section `sec:even`, Proposition `prop:inj`.
Parts: SingleRowBase, SingleRow, RowSum, SymPrepare, SumPrepare, DescentShape, DescentMoment,
DescentChange, DescentOrth, DescentReady, DescentStep, Descent. Last result: `prepared_zero`.
-/

/-! ### SingleRowBase -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common Finset
noncomputable section
variable {a b j : ℕ} {G : B1 a b} {z e : ℕ → Ordered.Slot a b}
set_option maxHeartbeats 1000000

theorem single_row {R C : Pred} {P : ℕ → Path.Powers → Prop}
    (shape : ∀ i, i ≤ j → z i ∈ Ordered.spanOf (P i))
    (size : ∀ i, i ≤ j → ∀ x y s t, P i ⟨y,x,t,s⟩ →
      dim a b i x y s t ∧ rim a b x y s t ∧ C x y (i+s) (i+t) ∧ x+1<a ∧ y+1<b)
    (same : ∀ i, 0 < i → e i = z i)
    (cor : e 0 + z 0 ∈ Ordered.spanOf (fun d => R d.s d.u d.y d.v))
    (gap : ∀ x y s t, R x y s t → dim a b 0 x y s t ∧ C x y s t)
    (ok : ∀ i, i ≤ j → ∀ x y s t, tbox a b i x y s t →
      Positive.M G (Ordered.wz a b * Positive.tail j i e * Ordered.mono ⟨y,x,t,s⟩) = 0) :
    ∃ T Z, Row G R C T Z ∧ tab Z = Positive.tail j 0 z := by
  have h (i : ℕ) : ∃ L : Poly a b, i ≤ j →
      L ∈ span a b (fun x y s t => P i ⟨y,x,t,s⟩) ∧ tab L = z i := by
    by_cases hi : i ≤ j
    · obtain ⟨L,hL⟩ := from_table (shape i hi)
      exact ⟨L,fun _ => hL⟩
    exact ⟨0,fun h => (hi h).elim⟩
  choose f hf using h
  obtain ⟨D,hD,eqD⟩ := from_table cor
  change D ∈ span a b R at hD
  let g := fun i => if i = 0 then D + f i else f i
  let Z := (finiteTail j f).r 0
  have eq : (finiteTail j g).r 0 = D + Z := by
    simp only [finiteTail,Z,Nat.sub_zero,zero_add,sum_range_succ',g,Nat.succ_ne_zero,
      if_false,if_true,pow_zero,one_mul]
    abel
  have both : Z ∈ span a b (fun x y s t => C x y s t ∧ x+1<a ∧ y+1<b) := by
    simp only [Z,finiteTail,Nat.sub_zero,zero_add]
    apply Submodule.sum_mem;intro i hi
    have h := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [show (v : Poly a b)^i = mono 0 0 i i by simp [mono,v,mul_pow]]
    apply shift_mem (hf i h).1
    intro x y s t p
    simpa only [zero_add] using (size i h x y s t p).2.2
  have cap : Z ∈ span a b C := span_mono (fun _ _ _ _ h => h.1) both
  refine ⟨finiteTail j g,Z,⟨finite_regular ?_ ?_ ok,?_,?_,cap,?_,
    span_mono (fun _ _ _ _ h => h.2) both⟩,tab_finite (fun i hi => (hf i hi).2) 0⟩
  · intro i hi
    unfold g;split
    · subst i
      rw [map_add,eqD,(hf _ hi).2,add_assoc,Positive.twice,add_zero]
    rw [same i (by omega),(hf _ hi).2]
  · intro i hi
    have s : f i ∈ span a b (dim a b i) := span_mono
      (fun x y s t h => (size i hi x y s t h).1) (hf _ hi).1
    unfold g;split
    · subst i;exact Submodule.add_mem _ (span_mono
        (fun x y s t h => (gap x y s t h).1) hD) s
    exact s
  · intro i hi
    simp only [finiteTail,g,if_neg hi.ne']
    split
    · rename_i h
      exact span_mono (fun x y s t p => (size i h x y s t p).2.1) (hf _ h).1
    exact Submodule.zero_mem _
  · rw [eq,add_assoc,CharTwo.add_self_eq_zero,add_zero];exact hD
  · rw [eq]
    exact Submodule.add_mem _ (span_mono (fun x y s t h => (gap x y s t h).2) hD) cap

end
end Harborth.EvenGrid.Inject
end

/-! ### SingleRow -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common Finset
noncomputable section
variable {a b j : ℕ} {G : B1 a b} {z e : ℕ → Ordered.Slot a b}
set_option maxHeartbeats 1000000

theorem rowA (hj : 0 < j) (R : Positive.ReadyA G j z)
    (shape : ∀ i, i ≤ j → z i ∈ Ordered.spanOf (Positive.ShapeA a b j i)) :
    ∃ T Z, Row G (gapA a b) (capA a b) T Z ∧ tab Z = Positive.tail j 0 z := by
  refine single_row shape ?_ R.same ?_ ?_ ?_
  · simp only [Positive.ShapeA,dim,rim,capA];intros;omega
  · exact Grid.lift_span (P:=Positive.deltaA a b)
      (by simp only [Positive.deltaA,gapA];intros;omega) R.correction
  · simp only [gapA,dim,capA];intros;omega
  · intro i hi x y s t h
    apply R.tests i hi
    simp only [Positive.testA,tbox] at *
    omega

theorem rowB (hj : 0 < j) (R : Positive.ReadyB G j z)
    (shape : ∀ i, i ≤ j → z i ∈ Ordered.spanOf (Positive.ShapeB a b j i)) :
    ∃ T Z, Row G (gapB a b) (capB a b) T Z ∧ tab Z = Positive.tail j 0 z := by
  refine single_row shape ?_ R.same ?_ ?_ ?_
  · simp only [Positive.ShapeB,dim,rim,capB];intros;omega
  · exact Grid.lift_span (P:=Positive.deltaB a b)
      (by simp only [Positive.deltaB,gapB];intros;omega) R.correction
  · simp only [gapB,dim,capB];intros;omega
  · intro i hi x y s t h
    apply R.tests i hi
    simp only [Positive.testB,tbox] at *
    omega

end
end Harborth.EvenGrid.Inject
end

/-! ### RowSum -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common Finset
noncomputable section
variable {a b : ℕ}

theorem row_sum {ι : Type} [Fintype ι] {R C : Pred} {G : B1 a b} (L : ι → Ordered.Slot a b)
    (h : ∀ i, ∃ T Z, Row G R C T Z ∧ tab Z = L i) :
    ∃ T Z, Row G R C T Z ∧ tab Z = ∑ i, L i := by
  choose T Z row eq using h
  let S : Tail a b :=
    { e := fun j => ∑ i, (T i).e j
      r := fun j => ∑ i, (T i).r j
      recurs := by
        intro j
        rw [mul_sum,← sum_add_distrib]
        exact sum_congr rfl fun i _ => (T i).recurs j
      finite := ⟨a, fun j hj => sum_eq_zero fun i _ => stop (row i).reg hj⟩ }
  refine ⟨S, ∑ i, Z i, ?_, by simp only [map_sum,eq]⟩
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_,?_⟩
  · exact fun j => Submodule.sum_mem _ fun i _ => (row i).reg.size j
  · intro j E he
    simp only [S,mul_sum,sum_mul,map_sum]
    exact sum_eq_zero fun i _ => (row i).reg.van j E he
  · exact fun j hj => Submodule.sum_mem _ fun i _ => (row i).edge j hj
  · simp only [S,← sum_add_distrib]
    exact Submodule.sum_mem _ fun i _ => (row i).diff
  · exact Submodule.sum_mem _ fun i _ => (row i).caps
  · exact Submodule.sum_mem _ fun i _ => (row i).bound
  · exact Submodule.sum_mem _ fun i _ => (row i).source

end
end Harborth.EvenGrid.Inject
end

/-! ### SymPrepare -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common (B1)
open Harborth.EvenGrid.Exchange (scalar)
noncomputable section
variable {a b : ℕ} {G : B1 a b} {U V : Tail a b} {D X Y : Poly a b}

private theorem same_positive (h : Input G D U V X Y) (sym : rev D = D) :
    (∀ i, 0 < i → U.r i = V.r i) ∧ center U D ∈ central a b ∧ center V D ∈ central a b :=
  sym_cap h.left.reg h.right.reg h.cen sym h.left.edge h.right.edge

private theorem same_center (h : Input G D U V X Y) (sym : rev D = D) :
    U.r 0 + Y ∈ central a b := by
  have z : U.r 0 + V.r 0 ∈ central a b := by
    rw [U.recurs 0,V.recurs 0,(same_positive h sym).1 1 (by decide),
      add_add_add_comm,CharTwo.add_self_eq_zero,add_zero]
    exact Submodule.add_mem _
      (span_mono (by unfold dim; intros; omega) (h.left.reg.size 0))
      (span_mono (by unfold dim; intros; omega) (h.right.reg.size 0))
  have q := Submodule.add_mem (central a b) z
    (span_mono (by unfold gapB; intros; omega) h.right.diff)
  rwa [← add_assoc,add_assoc (U.r 0),CharTwo.add_self_eq_zero,add_zero] at q

private theorem sym_bounds (h : Input G D U V X Y) (sym : rev D = D) :
    D ∈ four a b (2*a-1) (2*b-1) (a+b-2) (a+b-2) := by
  have k : D ∈ span a b (capB a b) := by
    rw [← sym]
    exact span_rev h.bounds (by unfold capA capB; intros; omega)
  exact span_mono (by unfold capA capB; intros; omega) (span_both h.bounds k)

set_option maxHeartbeats 700000 in
private theorem sym_ready (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : Input G D U V X Y) (sym : rev D = D)
    (ht : ∀ x y s t : ℕ, x<a → y<b → s<a → t+1<b → M G (wz * D * mono x y s t)=0) :
    Ready G U D := by
  have hd := sym_bounds h sym
  have hc := (same_positive h sym).2.1
  have rest := central_nonmax ha hb h.gone sym hd
    (fun _ _ _ _ => edge_zero h.edge h.left.reg) ht
  obtain ⟨N,sum,nx,caps,orth⟩ := half_orth sym h.alt hd hc
    (span_mono (by unfold capA; intros; omega) h.left.bound)
    (span_mono (by unfold capB; intros; omega) h.right.caps)
    (same_center h sym) h.test rest
  have calculation := half_calc ha hb h.alt h.gone
    (span_mono (by unfold capA; intros; omega) h.bounds) sum nx caps orth
  refine ⟨⟨h.left.reg,hc,sym,h.gone⟩,h.alt,?_⟩
  intro e he g hg t ht y hy
  exact (calculation e he.le g hg t ht y hy).trans (edge_left h.edge e he g hg t ht y hy)

theorem symmetric_prepared (ha : 2 ≤ a) (hb : 2 ≤ b) {X Y : Poly a b}
    (h : Both G D U V X Y) (sym : rev D = D) : Prepared G D := by
  obtain ⟨u,v⟩ := h
  rw [sym] at v
  have s : rev (swap D) = swap D := by rw [← swap_rev,sym]
  refine ⟨U,V,sym_ready ha hb u sym ?_,sym_ready hb ha v s ?_,(same_positive u sym).1⟩
  · intro x y r t hx hy hr ht
    apply scalar.injective
    rw [← M_swap,map_zero,map_mul swap,map_mul swap,swap_wz,swap_mono]
    exact edge_zero v.edge v.left.reg hy hx ht hr
  · intro x y r t hx hy hr ht
    have k := congrArg scalar (edge_zero u.edge u.left.reg hy hx ht hr)
    rwa [← M_swap,map_zero,map_mul swap,map_mul swap,swap_wz,swap_mono] at k

end
end Harborth.EvenGrid.Inject
end

/-! ### SumPrepare -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common (B1 K A s u)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ} {G : B1 a b} {D : Poly a b} {U V T : Tail a b}
set_option maxHeartbeats 700000

variable {X Y : Poly a b}

def sumSystem (U V : Tail a b) : Tail a b where
  e i := U.e i + V.e i
  r i := U.r i + V.r i
  recurs i := by rw [U.recurs i,V.recurs i,mul_add,add_add_add_comm]
  finite := by
    obtain ⟨n,hn⟩ := U.finite
    obtain ⟨m,hm⟩ := V.finite
    exact ⟨max n m,fun i h => by rw [hn i (by omega),hm i (by omega),add_zero]⟩

theorem regular_sumSystem (hu : Regular G U) (hv : Regular G V) : Regular G (sumSystem U V) := by
  refine ⟨fun i => Submodule.add_mem _ (hu.size i) (hv.size i),?_⟩
  intro i E he
  simp only [sumSystem,mul_add,add_mul,map_add,hu.van i E he,hv.van i E he,add_zero]

theorem vanish_sum_rev (hv : Vanish G D) : Vanish G (D + rev D) := by
  intro i p q r hp hi e
  rw [map_add,tab_rev]
  change tab D i p q r + tab D q r i p = 0
  rw [hv i p q r hp hi e,zero_add]
  apply hv q r i p hp.symm hi.symm
  rw [← e]
  exact G.separate _ _ (by simp [Common.ends,hp,hi])

theorem sumSystem_cen (hc : D + (U.r 0 + rev (V.r 0)) ∈ central a b) :
    center (sumSystem U V) (D + rev D) ∈ central a b := by
  have hr : rev (D + (U.r 0 + rev (V.r 0))) ∈ central a b :=
    span_rev hc (by intros;omega)
  have lin (f g : Poly a b) : rev (f+g) = rev f + rev g := map_add (rename flip) _ _
  have h := Submodule.add_mem _ hc hr
  simp only [lin,rev_rev] at h
  simp only [center,sumSystem,lin]
  exact (show D + rev D + (U.r 0 + V.r 0 + (rev (U.r 0) + rev (V.r 0))) =
    D + (U.r 0 + rev (V.r 0)) + (rev D + (rev (U.r 0) + V.r 0)) by ac_rfl).symm ▸ h

theorem Input.sum_start (ha : 2 ≤ a) (hb : 2 ≤ b) (h : Input G D U V X Y)
    (ht : T.r 0 = U.r 0 + V.r 0) : Start G T (D + rev D) :=
  start_id ha hb (span_mono (by unfold capA;intros;omega) h.bounds)
    h.gone h.alt h.right.reg ht (edge_left h.edge) (edge_right G h.other)

theorem sum_prepared (ha : 2 ≤ a) (hb : 2 ≤ b) (h : Both G D U V X Y) :
    Prepared G (D + rev D) := by
  have core : Core G (sumSystem U V) (D + rev D) :=
    ⟨regular_sumSystem h.1.left.reg h.1.right.reg,sumSystem_cen h.1.cen,rev_twice D,
      vanish_sum_rev h.1.gone⟩
  have alt : diag (D + rev D) = 0 := by
    rw [diag,map_add,← diag,← diag,diag_rev,CharTwo.add_self_eq_zero]
  refine ⟨sumSystem U V,sumSystem U V,⟨core,alt,h.1.sum_start ha hb rfl⟩,
    ⟨core.swap,?_,?_⟩,fun _ _ => rfl⟩
  · rw [← swap_diag,alt,map_zero]
  · have eq : swap (D + rev D) = swap (rev D) + rev (swap (rev D)) := by
      rw [map_add,← swap_rev (rev D),rev_rev,add_comm]
    rw [eq]
    apply h.2.sum_start hb ha
    change swap (U.r 0 + V.r 0) = swap (V.r 0) + swap (U.r 0)
    rw [map_add,add_comm]

end
end Harborth.EvenGrid.Inject
end

/-! ### DescentShape -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common MvPolynomial Finset
noncomputable section
variable {a b : ℕ}
set_option maxHeartbeats 900000
variable {G : B1 a b} {T : Tail a b} {J : Poly a b}

theorem Strong.r_mem (h : Strong G T) (i : ℕ) :
    T.r i ∈ span a b (grade a b (i+1)) := by
  induction i using backwards T with
  | z i hz => rw [hz]; exact Submodule.zero_mem _
  | step i ih =>
    rw [T.recurs i,show (v : Poly a b) = mono 0 0 1 1 by simp [v,mono]]
    refine Submodule.add_mem _ (span_mono ?_ (h.size i)) (shift_mem ih ?_)
    · intro x y s t k; unfold dim at k; exact ⟨0,by omega⟩
    · rintro x y s t ⟨d,k⟩; exact ⟨d+1,by omega⟩

def slim (a b : ℕ) : Pred := fun x y s t =>
  x+s+3 ≤ 2*a ∧ y+t+3 ≤ 2*b ∧ x+t+3 ≤ a+b ∧ y+s+3 ≤ a+b

theorem Next.rest (H : Next G T J) :
    J + T.r 0 ∈ span a b (fun _ _ s t => s+1<a ∧ t+1<b) := by
  have e : J + T.r 0 = center T J + rev (T.r 0) := by
    rw [center,add_assoc,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rw [e]
  exact Submodule.add_mem _ (span_mono (by intros;omega) H.cen)
    (span_rev (H.toStrong.r_mem 0) (by rintro _ _ _ _ ⟨d,k⟩; omega))

theorem Next.bounds (H : Next G T J) : J ∈ span a b (slim a b) := by
  have e : J = center T J + (T.r 0 + rev (T.r 0)) := by
    rw [center,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rw [e]
  refine Submodule.add_mem _ (span_mono ?_ H.cen) (Submodule.add_mem _
    (span_mono ?_ (H.toStrong.r_mem 0)) (span_rev (H.toStrong.r_mem 0) ?_))
  · unfold slim; intros; omega
  all_goals rintro _ _ _ _ ⟨d,k⟩; unfold slim; omega

theorem Next.equation (H : Next G T J) :
    ∑ p, ∑ q, weight s p ^ 2 * weight u q ^ 2 * s p * u q * (tab J q p q p)^2 =
    M G (wz * J^2) := by
  have hs : tab J ∈ Ordered.spanOf (Grid.support a b) := by
    have k := H.bounds
    clear H
    induction k using Submodule.span_induction with
    | mem f m =>
      obtain ⟨x,y,s,t,h,rfl⟩ := m
      rw [tab_mono]
      exact Ordered.mon_mem _ (by simp only [Grid.support]; unfold slim at h; omega)
    | zero => simp
    | add _ _ _ _ i j => rw [map_add];exact Submodule.add_mem _ i j
    | smul c _ _ i => rw [map_smul];exact Submodule.smul_mem _ _ i
  have k := Grid.half_mask G hs
  rw [Grid.column hs H.vanJ] at k
  change _ = Positive.M G (tab (wz * J^2))
  rw [sq,← mul_assoc,map_mul tab,map_mul tab,tab_wz]
  have hr : tab J = Ordered.rev (tab J) := by rw [←tab_rev,H.sym]
  refine Eq.trans ?_ ((congrArg (Positive.M G) (congrArg (Ordered.wz a b * tab J * ·) hr)).symm)
  rw [Positive.via]
  refine Eq.trans ?_ k
  rw [sum_comm]
  apply sum_congr rfl; intro q _
  rw [mul_sum]
  apply sum_congr rfl; intro p _
  ring
end
end Harborth.EvenGrid.Inject
end

/-! ### DescentMoment -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common MvPolynomial Finset
noncomputable section
variable {a b : ℕ}
set_option maxHeartbeats 900000
variable {G : B1 a b} {T : Tail a b} {J : Poly a b}

theorem Next.moment (H : Next G T J) {e g h y : ℕ}
    (he : e ≤ a) (hg : g < a) (hh : h ≤ b) (hy : y < b) :
    M G (((mono e 0 g 0 + mono g 0 e 0) * (mono 0 h 0 y + mono 0 y 0 h)) * J) = 0 := by
  let f : Poly a b := (mono e 0 g 0 + mono g 0 e 0) * (mono 0 h 0 y + mono 0 y 0 h)
  have k : f ∈ span a b (fun x y s t => x ≤ a ∧ y ≤ b ∧ s ≤ a ∧ t ≤ b) := by
    simp only [f,add_mul,mul_add,mono_mul]
    repeat' first | apply Submodule.add_mem | apply mono_mem | omega
  have z : wz * quot f = f := by
    have l : low f = 0 := by
      have X : px (a-1) f = 0 := by
        simp only [f,add_mul,mul_add,mono_mul,px,map_add,onMono_apply,zero_add,add_zero,
          add_comm g e,CharTwo.add_self_eq_zero]
      have Y : py (b-1) f = 0 := by
        simp only [f,add_mul,mul_add,mono_mul,py,map_add,onMono_apply,zero_add,add_zero,
          add_comm y h,CharTwo.add_self_eq_zero]
      rw [low,X,Y,map_zero,zero_add,zero_add]
    rw [quot_eq,l,add_zero]
  have q : quot f ∈ span a b (ordinary a b 0) := by
    rw [← z] at k
    refine span_iff.mpr fun m hm => ?_
    simp only [ordinary,add_zero]
    exact ⟨quotient_bound k m hm 0 a (fun _ w => w.1),
      quotient_bound k m hm 1 b (fun _ w => w.2.1),
      quotient_bound k m hm 2 a (fun _ w => w.2.2.1),
      quotient_bound k m hm 3 b (fun _ w => w.2.2.2)⟩
  have t := H.van 0 _ q
  rw [mul_right_comm,z] at t
  have r := free_target G (span_mul k H.rest (by intros;omega))
  rw [mul_add,map_add,t,add_zero] at r
  exact r

theorem Next.diagonal (H : Next G T J) (q : A b) (p : A a) :
    tab J q p q p = 0 := by
  have v (n : A a) (m : A b) := derivative_diag H.equation
    (min a n.val) (min_le_left _ _) (n.val-a) (by omega)
    (min b m.val) (min_le_left _ _) (m.val-b) (by omega)
  have z : (fun r => weight s r ^ 2 * tab J q r q r) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero Ordered.s_injective
    intro n
    have w : (fun i => weight u i ^ 2 * ∑ r, weight s r ^ 2 * tab J i r i r * s r ^ n.val) = 0 := by
      apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero Ordered.u_injective
      intro m
      have k := v n m
      rw [H.moment (min_le_left _ _) (by omega) (min_le_left _ _) (by omega),
        show min a n.val + (n.val-a) = n.val by omega,
        show min b m.val + (m.val-b) = m.val by omega,sum_comm] at k
      refine Eq.trans ?_ k
      apply sum_congr rfl; intro i _
      simp only [mul_sum,sum_mul]
      apply sum_congr rfl; intro r _
      ring
    exact (mul_eq_zero.mp (congrFun w q)).resolve_left (pow_ne_zero 2
      (Ordered.weight_nonzero Ordered.u_injective q))
  exact (mul_eq_zero.mp (congrFun z p)).resolve_left (pow_ne_zero 2
    (Ordered.weight_nonzero Ordered.s_injective p))

theorem Next.alt (H : Next G T J) (ha : 2 ≤ a) (hb : 2 ≤ b) : diag J = 0 :=
  diag_of_grid ha hb (span_mono (by unfold slim;intros;omega) H.bounds) H.diagonal
end
end Harborth.EvenGrid.Inject
end

/-! ### DescentChange -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common MvPolynomial Finset
noncomputable section
variable {a b : ℕ}
set_option maxHeartbeats 900000
variable {G : B1 a b} {T : Tail a b} {J : Poly a b}

private def adjust (T : Tail a b) (f : Poly a b) : Tail a b where
  e i := if i=0 then T.e i + f else T.e i
  r i := if i=0 then T.r i + f else T.r i
  recurs i := by
    cases i with
    | zero => simp only [↓reduceIte,Nat.succ_ne_zero]; rw [T.recurs 0,add_right_comm]
    | succ i => exact T.recurs _
  finite := by
    obtain ⟨n,hn⟩ := T.finite
    refine ⟨n+1,fun i hi => ?_⟩
    rw [if_neg (by omega),hn _ (by omega)]

theorem wzSmall : (wz : Poly a b) ∈ span a b (fun _ _ s t => s ≤ 1 ∧ t ≤ 1) := by
  rw [show (wz : Poly a b) = mono 1 1 0 0 + mono 1 0 0 1 +
    (mono 0 1 1 0 + mono 0 0 1 1) by simp [wz,mono];ring]
  repeat' first | apply Submodule.add_mem | apply mono_mem | omega

theorem Next.adjusted (H : Next G T J) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    ∃ S, Next G S J ∧ J = S.r 0 + rev (S.r 0) := by
  have s : rev (center T J) = center T J := by
    rw [center,rev,map_add,←rev,←rev,H.sym,rev_twice]
  have d : diag (center T J) = 0 := by
    rw [center,diag,map_add,map_add,←diag,←diag,←diag,H.alt ha hb,diag_rev,
      CharTwo.add_self_eq_zero,zero_add]
  obtain ⟨f,hf,e⟩ := split_half H.cen s d
  have e' : J = (adjust T f).r 0 + rev ((adjust T f).r 0) := by
    simp only [adjust,↓reduceIte,rev,map_add]
    rw [add_add_add_comm,←rev,←rev,← e,center,add_left_comm,CharTwo.add_self_eq_zero,add_zero]
  refine ⟨adjust T f,⟨⟨?_,?_⟩,?_,H.sym,H.vanJ⟩,e'⟩
  · intro i
    cases i with
    | zero =>
      exact Submodule.add_mem _ (H.size 0) (span_mono (by unfold dim; intros; omega) hf)
    | succ i => exact H.size _
  · intro i E hE
    cases i with
    | zero =>
      change M G (wz * (T.r 0 + f) * E) = _
      rw [mul_add,add_mul,map_add,H.van _ _ hE,zero_add]
      apply free_target
      rw [mul_assoc]
      have k : f * E ∈ span a b (fun _ _ s t => s+2<2*a ∧ t+2<2*b) :=
        span_mul hf hE (by unfold ordinary; intros;omega)
      exact span_mul wzSmall k (by intros;omega)
    | succ i => exact H.van _ _ hE
  · rw [center,← e',CharTwo.add_self_eq_zero]
    exact Submodule.zero_mem _
end
end Harborth.EvenGrid.Inject
end

/-! ### DescentOrth -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common MvPolynomial Finset
noncomputable section
variable {a b : ℕ}
set_option maxHeartbeats 900000
variable {G : B1 a b} {T : Tail a b} {J : Poly a b}

theorem Strong.mixed (H : Strong G T) (d i : ℕ) (E : Poly a b)
    (h : E ∈ span a b (fun x y s t => x<a+i+d ∧ y<b+i+d ∧ s+d<a ∧ t+d<b)) :
    M G (wz * T.r i * E) = 0 := by
  induction d generalizing i E with
  | zero => exact H.van i E h
  | succ d ih =>
    have z : M G (wz * T.e i * E) = 0 := by
      apply free_target
      rw [mul_assoc]
      have k : T.e i * E ∈ span a b (fun _ _ s t => s+2<2*a ∧ t+2<2*b) :=
        span_mul (H.size i) h (by unfold dim; intros;omega)
      exact span_mul wzSmall k (by intros;omega)
    rw [T.recurs i,mul_add,add_mul,map_add,z,zero_add,
      show wz * (v * T.r (i+1)) * E = wz * T.r (i+1) * (v * E) by ac_rfl]
    apply ih
    rw [show (v : Poly a b) = mono 0 0 1 1 by simp [v,mono]]
    exact shift_mem h (by intros;omega)

theorem Next.orth (H : Next G T J) (e : J = T.r 0 + rev (T.r 0)) :
    M G (wz * J * T.r 0) = 0 := by
  have m : M G (wz * T.r 0 * rev (T.r 0)) = 0 := by
    have h : rev (T.r 0) ∈ span a b (fun x y s t => grade a b 1 s t x y) :=
      span_rev (H.toStrong.r_mem 0) (by intros;assumption)
    apply span_test h
    rintro x y s t ⟨d,k⟩
    exact H.toStrong.mixed d 0 _ (mono_mem (by omega))
  have r : M G (wz * rev (T.r 0)^2) = 0 := by
    have h : rev (T.r 0) ∈ span a b (fun _ _ s t => s+1<a ∧ t+1<b) :=
      span_rev (H.toStrong.r_mem 0) (by rintro _ _ _ _ ⟨d,k⟩;omega)
    have k : rev (T.r 0)^2 ∈ span a b (fun _ _ s t => s+2<2*a ∧ t+2<2*b) := by
      rw [sq]; exact span_mul h h (by intros;omega)
    exact free_target G (span_mul wzSmall k (by intros;omega))
  have q := H.equation.symm
  simp only [H.diagonal,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sum_const_zero] at q
  rw [e,CharTwo.add_sq,mul_add,map_add,r,add_zero] at q
  rw [e,mul_add,add_mul,map_add,mul_right_comm wz (rev _),m,add_zero,mul_assoc,←sq,q]
end
end Harborth.EvenGrid.Inject
end

/-! ### DescentReady -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common MvPolynomial Finset
noncomputable section
variable {a b : ℕ}
set_option maxHeartbeats 900000
variable {G : B1 a b} {T : Tail a b} {J : Poly a b}

theorem Next.ready (H : Next G T J) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (d : J = T.r 0 + rev (T.r 0)) : Ready G T J := by
  refine ⟨⟨H.toStrong.reg,span_mono (by intros;omega) H.cen,H.sym,H.vanJ⟩,H.alt ha hb,?_⟩
  have hn : T.r 0 ∈ span a b (slim a b) :=
    span_mono (by rintro _ _ _ _ ⟨n,k⟩;unfold slim;omega) (H.toStrong.r_mem 0)
  have cap : xi * X 1 * J * T.r 0 ∈ four a b (4*a-2) (4*b-2) (2*(a+b)-2) (2*(a+b)-2) := by
    have k : xi * X 1 * J ∈ span a b (fun x y s t => x+s+2 ≤ 2*a ∧ y+t+2 ≤ 2*b ∧
        x+t+1 ≤ a+b ∧ y+s+1 ≤ a+b) := by
      rw [show (xi * X 1 : Poly a b) = mono 1 1 0 0 + mono 0 1 1 0 by simp [xi,mono]; ring,
        add_mul]
      exact Submodule.add_mem _ (shift_mem H.bounds (by unfold slim; intros;omega))
        (shift_mem H.bounds (by unfold slim; intros;omega))
    exact span_mul k hn (by unfold slim;intros;omega)
  intro e he g hg h hh y hy
  rw [half_calc ha hb (H.alt ha hb) H.vanJ
    (span_mono (by unfold slim;intros;omega) H.bounds) d
    (span_mono (by unfold slim;intros;omega) hn) cap (H.orth d) e he.le g hg h hh y hy]
  have z : mono e y g h + mono g y e h ∈ span a b (fun _ _ s t => s<a ∧ t≤b) :=
    Submodule.add_mem _ (mono_mem ⟨hg,hh⟩) (mono_mem ⟨he,hh⟩)
  have k := free_target G (span_mul z H.rest (by intros;omega))
  rw [mul_add,map_add,CharTwo.add_eq_zero] at k
  exact k

theorem Next.prepared (H : Next G T J) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    Prepared G J := by
  obtain ⟨S,k,d⟩ := H.adjusted ha hb
  refine ⟨S,S,k.ready ha hb d,k.swap.ready hb ha ?_,fun _ _ => rfl⟩
  rw [d,map_add,swap_rev]
  rfl
end
end Harborth.EvenGrid.Inject
end

/-! ### DescentStep -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common MvPolynomial Finset
noncomputable section
variable {a b : ℕ}
set_option maxHeartbeats 900000

theorem prepared_zero_of
    (first : ∀ {a b : ℕ} {G : B1 a b} {T : Tail a b} {J : Poly a b},
      2 ≤ a → 2 ≤ b → Ready G T J → DoneX G T J)
    (ha : 2 ≤ a) (hb : 2 ≤ b) {G : B1 a b} {J : Poly a b} (h : Prepared G J) : J = 0 := by
  induction J using WellFounded.induction (measure (fun J : Poly a b => J.totalDegree)).wf with
  | h J ih =>
    obtain ⟨T,T',A,B,e⟩ := h
    have dx := first ha hb A
    have dy := first hb ha B
    have py := exchange (positive_of hb ha B.toCore dy)
    have p : PositiveY G T := by
      intro i x y s t k
      rw [e i k.2.2.2.2.2.2]
      exact py _ _ _ _ _ k
    obtain ⟨S,F,rfl,H⟩ := division ha hb A.toCore dx ⟨swap_dvd dy.1,p⟩
    by_cases z : F = 0
    · rw [z,mul_zero]
    have small : F.totalDegree < (wz*F).totalDegree := by
      rw [totalDegree_mul_of_isDomain wz_ne z]
      exact Nat.lt_add_of_pos_left wz_degree
    exact (congrArg (wz * ·) (ih F small (H.prepared ha hb))).trans (mul_zero _)

end
end Harborth.EvenGrid.Inject
end

/-! ### Descent -/
section
namespace Harborth.EvenGrid.Inject
open Harborth.Common
variable {a b : ℕ}

theorem prepared_zero (ha : 2 ≤ a) (hb : 2 ≤ b) {G : B1 a b} {J : Poly a b}
    (h : Prepared G J) : J = 0 :=
  prepared_zero_of (fun ha hb h => first ha hb h) ha hb h

end Harborth.EvenGrid.Inject
end
