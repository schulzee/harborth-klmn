import Harborth.OneGrid.Systems.Systems
import Harborth.Count.Common.Slot
import Harborth.Count.Odd.Division
import Harborth.OneGrid.Systems.Mask
import Harborth.OddGrid.TransferDivide

/-!
# One grid: systems of lift type: Diag
Paper: Sections `sec:lifts` and `sec:systems`.
Parts: Like, Products, LikeProducts, Dir, Iso, Complement, Deriv, DiagGrid, DiagR, Space. Last
result: `diag_direct`.
-/

/-! ### Like -/
section
namespace Harborth.OddGrid.Slot
open MvPolynomial
noncomputable section
variable {a b : ℕ} (G : B1 a b 1)

theorem tail_ind (T : Tail a b) (P : ℕ → Prop) (z : ∀ i, T.r i = 0 → P i)
    (step : ∀ i, P (i+1) → P i) (i : ℕ) : P i := by
  obtain ⟨n,h⟩ := T.finite
  suffices ∀ k i, n ≤ i+k → P i from this n i (by omega)
  intro k
  induction k with
  | zero => exact fun i hi => z i (h i (by omega))
  | succ k ih => exact fun i hi => step i (ih (i+1) (by omega))

theorem v_pow (d : ℕ) : (v : Poly a b)^d = mono 0 0 d d := by simp [v,mono,mul_pow]

theorem wz_mem : (wz : Poly a b) ∈ span a b (fun x y s t => x+s=1 ∧ y+t=1) := by
  rw [show (wz : Poly a b) = mono 1 1 0 0 + mono 1 0 0 1 + mono 0 1 1 0 + mono 0 0 1 1 by
    simp [wz,mono]; ring]
  repeat' first | apply Submodule.add_mem | exact mono_mem (by decide)

theorem pre_free {f : Poly a b}
    (h : f ∈ span a b (fun _ _ s t => s+1 < 2*a ∧ t+1 < 2*b)) : M G (wz*f) = 0 := by
  apply free_target
  exact span_mul wz_mem h (by intros; omega)

theorem like_tail (T U : Tail a b) (l : ℕ) (L : Poly a b)
    (early : ∀ d i, i < d → M G (wz * ((v^i * T.e (l+i)) * (L * rev (v^d * U.e d)))) = 0)
    (test : ∀ d, M G (wz * T.r (l+d) * (v^d * (L * rev (v^d * U.e d)))) = 0) :
    M G (wz * L * T.r l * rev (U.r 0)) = 0 := by
  suffices ∀ d, M G (wz * L * T.r l * rev (v^d * U.r d)) = 0 by simpa using this 0
  intro d
  induction d using tail_ind U with
  | z d h => simp [h,rev]
  | step d ih =>
    have hh : ∀ i ≤ d, M G (wz * ((v^i * T.r (l+i)) * (L * rev (v^d * U.e d)))) = 0 := by
      intro i hi
      induction hi using Nat.decreasingInduction with
      | self => rw [mul_comm (v^d) (T.r _),mul_assoc (T.r _),← mul_assoc]; exact test d
      | of_succ i hi recH =>
        rw [T.recurs (l+i),mul_add,add_mul,mul_add,map_add,early d i hi,zero_add,
          ← mul_assoc (v^i),← pow_succ,Nat.add_assoc]
        exact recH
    rw [U.recurs d,mul_add,← mul_assoc (v^d),← pow_succ,
      show ∀ f g : Poly a b, rev (f+g) = rev f + rev g from fun _ _ => map_add (rename flip) _ _,
      mul_add,map_add,ih,add_zero]
    have h := hh 0 (by omega)
    rw [pow_zero,one_mul,Nat.add_zero,mul_left_comm (T.r l),← mul_assoc,← mul_assoc] at h
    exact h

end
end Harborth.OddGrid.Slot
end

/-! ### Products -/
section
namespace Harborth.OddGrid.Slot
open MvPolynomial
noncomputable section
variable {a b : ℕ} {P Q : Pred} {f : Poly a b}

theorem mono_span (x y s t : ℕ) (h : f ∈ span a b P)
    (g : ∀ i j k l, P i j k l → Q (x+i) (y+j) (s+k) (t+l)) :
    mono x y s t * f ∈ span a b Q := by
  induction h using Submodule.span_induction with
  | mem _ e =>
    obtain ⟨i,j,k,l,u,rfl⟩ := e
    rw [mono_mul]; exact mono_mem (g i j k l u)
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ i j => rw [mul_add]; exact Submodule.add_mem _ i j
  | smul c _ _ i => rw [mul_smul_comm]; exact Submodule.smul_mem _ c i

theorem vtest (d g h : ℕ) (hf : f ∈ span a b P)
    (u : ∀ x y s t, P x y s t → Q (g+(d+s)) (h+(d+t)) (d+x) (d+y)) :
    v^d * (mono g h 0 0 * rev (v^d * f)) ∈ span a b Q := by
  induction hf using Submodule.span_induction with
  | mem _ e =>
    obtain ⟨i,j,k,l,z,rfl⟩ := e
    rw [v_pow,mono_mul,rev_mono,mono_mul,mono_mul]
    simp only [zero_add]
    exact mono_mem (u i j k l z)
  | zero => simp [rev]
  | add _ _ _ _ i j =>
    simp only [rev,mul_add,map_add] at *
    exact Submodule.add_mem _ i j
  | smul c _ _ i =>
    simp only [rev,mul_smul_comm,map_smul] at *
    exact Submodule.smul_mem _ c i

theorem early_free (G : B1 a b 1) (d i g h : ℕ) {p : Poly a b}
    (hf : f ∈ span a b P) (hp : p ∈ span a b Q)
    (u : ∀ x y s t X Y S T, P x y s t → Q X Y S T →
      i+s+X+1 < 2*a ∧ i+t+Y+1 < 2*b) :
    M G (wz * ((v^i * f) * (mono g h 0 0 * rev (v^d * p)))) = 0 := by
  apply pre_free
  rw [v_pow,v_pow]
  have h₁ := mono_span 0 0 i i (Q:=fun _ _ s t => ∃ x y S T, P x y S T ∧ s=i+S ∧ t=i+T) hf
    (by intros x y s t hp; exact ⟨x,y,s,t,hp,rfl,rfl⟩)
  have h₂ := mono_span 0 0 d d (Q:=fun x y _ _ => ∃ s t, Q x y s t) hp
    (by intros x y s t hq; exact ⟨s,t,by simpa⟩)
  have h₃ := span_rev (Q:=fun _ _ s t => ∃ u v, Q s t u v) h₂ (by intros; assumption)
  have h₄ := mono_span g h 0 0 (Q:=fun _ _ s t => ∃ u v, Q s t u v) h₃ (by simp)
  apply span_mul h₁ h₄
  rintro _ _ _ _ _ _ x y ⟨X,Y,S,T,p,rfl,rfl⟩ ⟨s,t,q⟩
  exact u X Y S T x y s t p q

end
end Harborth.OddGrid.Slot
end

/-! ### LikeProducts -/
section
namespace Harborth.OddGrid.Slot
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {S T : System a b} {l g h : ℕ}

theorem likeA (hs : Lift G S) (ht : Lift G T) (hg : g ≤ l-1) (hh : h ≤ l) :
    M G (wz * mono g h 0 0 * S.A.r l * rev (T.A.r 0)) = 0 := by
  apply like_tail
  · intro d i hi
    apply early_free G d i g h (hs.dimA (l+i)) (ht.dimA d)
    unfold shapeA; intros; omega
  · intro d
    apply hs.vanA
    apply vtest d g h (ht.dimA d)
    unfold shapeA testA; intros; omega

theorem likeB (hs : Lift G S) (ht : Lift G T) (hg : g ≤ l-1) (hh : h ≤ l) :
    M G (wz * mono g h 0 0 * S.B.r l * rev (T.B.r 0)) = 0 := by
  apply like_tail
  · intro d i hi
    apply early_free G d i g h (hs.dimB (l+i)) (ht.dimB d)
    unfold shapeB; intros; omega
  · intro d
    apply hs.vanB
    apply vtest d g h (ht.dimB d)
    unfold shapeB testB; intros; omega

theorem likeC (hs : Central G S) (ht : Central G T) (hg : g ≤ l-1) (hh : h ≤ l) :
    M G (wz * mono g h 0 0 * S.A.r l * rev (T.A.r 0)) = 0 := by
  apply like_tail
  · intro d i hi
    apply early_free G d i g h (hs.dimA (l+i)) (ht.dimA d)
    intros; omega
  · intro d
    apply hs.vanA
    apply vtest d g h (ht.dimA d)
    intros; omega

end
end Harborth.OddGrid.Slot
end

/-! ### Dir -/
section
namespace Harborth.OddGrid.Slot
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {S : System a b}

def tailA (a b i : ℕ) : Pred := fun x y s t =>
  x < a ∧ y < b ∧ x+s+i < 2*a ∧ y+t+i < 2*b ∧ x+t+i < a+b ∧ y+s+i+1 < a+b

theorem boundA (hs : Lift G S) (i : ℕ) : S.A.r i ∈ span a b (tailA a b i) := by
  induction i using tail_ind S.A with
  | z i h => rw [h]; exact Submodule.zero_mem _
  | step i ih =>
    rw [S.A.recurs i]
    apply Submodule.add_mem
    · apply span_mono _ (hs.dimA i)
      unfold shapeA tailA; intros; omega
    rw [show (v : Poly a b) = mono 0 0 1 1 by simp [v,mono]]
    apply mono_span _ _ _ _ ih
    unfold tailA; intros; omega

def tailB (a b i : ℕ) : Pred := fun x y s t =>
  x < a ∧ y < b ∧ x+s+i < 2*a ∧ y+t+i < 2*b ∧ x+t+i+1 < a+b ∧ y+s+i < a+b

theorem boundB (hs : Lift G S) (i : ℕ) : S.B.r i ∈ span a b (tailB a b i) := by
  induction i using tail_ind S.B with
  | z i h => rw [h]; exact Submodule.zero_mem _
  | step i ih =>
    rw [S.B.recurs i]
    apply Submodule.add_mem
    · apply span_mono _ (hs.dimB i)
      unfold shapeB tailB; intros; omega
    rw [show (v : Poly a b) = mono 0 0 1 1 by simp [v,mono]]
    apply mono_span _ _ _ _ ih
    unfold tailB; intros; omega

def tailC (a b i : ℕ) : Pred := fun x y s t =>
  x < a ∧ y < b ∧ x+s+i+1 < 2*a ∧ y+t+i+1 < 2*b ∧ x+t+i+1 < a+b ∧ y+s+i+1 < a+b

theorem boundC (hs : Central G S) (i : ℕ) : S.A.r i ∈ span a b (tailC a b i) := by
  induction i using tail_ind S.A with
  | z i h => rw [h]; exact Submodule.zero_mem _
  | step i ih =>
    rw [S.A.recurs i]
    apply Submodule.add_mem
    · apply span_mono _ (hs.dimA i)
      unfold tailC; intros; omega
    rw [show (v : Poly a b) = mono 0 0 1 1 by simp [v,mono]]
    apply mono_span _ _ _ _ ih
    unfold tailC; intros; omega

def directed (a b : ℕ) := four a b (2*a) (2*b) (a+b) (a+b-1)
theorem bound_direct (hs : Lift G S) : S.direct ∈ directed a b := by
  unfold System.direct directed four
  apply Submodule.add_mem
  · apply span_mono _ (boundA hs 0)
    unfold tailA; intros; omega
  · apply span_rev (boundB hs 0)
    unfold tailB; intros; omega

end
end Harborth.OddGrid.Slot
end

/-! ### Iso -/
section
namespace Harborth.OddGrid.Slot
open MvPolynomial
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {S T : System a b}

theorem direct_prod {f g : Poly a b} (hf : f ∈ directed a b) (hg : g ∈ directed a b) :
    f * rev g ∈ span a b (fun i j k l =>
      i+k+1 < 4*a ∧ j+l+1 < 4*b ∧ i+l+2 < 2*a+2*b ∧ j+k+2 < 2*a+2*b) := by
  unfold directed four at *
  have h := span_rev (Q:=fun i j k l =>
    i+k < 2*a ∧ j+l < 2*b ∧ j+k < a+b ∧ i+l < a+b-1) hg (by intros; omega)
  apply span_mul hf h
  intros; omega

theorem mixed_iso (hs : Lift G S) (ht : Lift G T)
    (h : M G (wz * S.A.r 0 * T.B.r 0) = 0) :
    M G (wz*S.direct*rev T.direct) = 0 := by
  have hA := likeA hs ht (l:=0) (g:=0) (h:=0) le_rfl le_rfl
  have hB := likeB ht hs (l:=0) (g:=0) (h:=0) le_rfl le_rfl
  simp only [mono,pow_zero,one_mul,mul_one] at hA hB
  have hC : M G (wz * (rev (S.B.r 0) * rev (T.A.r 0))) = 0 := by
    apply pre_free
    have h₁ := span_rev (Q:=fun _ _ s t => s < a ∧ t < b) (boundB hs 0)
      (by unfold tailB; intros; omega)
    have h₂ := span_rev (Q:=fun _ _ s t => s < a ∧ t < b) (boundA ht 0)
      (by unfold tailA; intros; omega)
    apply span_mul h₁ h₂
    intros; omega
  rw [System.direct,System.direct,show rev (T.A.r 0 + rev (T.B.r 0)) =
    rev (T.A.r 0) + rev (rev (T.B.r 0)) from map_add (rename flip) _ _,rev_rev,
    show wz*(S.A.r 0+rev (S.B.r 0))*(rev (T.A.r 0)+T.B.r 0) =
      wz*S.A.r 0*rev (T.A.r 0) + wz*T.B.r 0*rev (S.B.r 0) +
      wz*S.A.r 0*T.B.r 0 + wz*(rev (S.B.r 0)*rev (T.A.r 0)) by ring,
    map_add,map_add,map_add,hA,hB,h,hC]
  simp

theorem pair_iso (hs : Lift G S) (ht : Lift G T)
    (h : M G (wz * S.A.r 0 * T.B.r 0) = 0) (g : M G (wz * T.A.r 0 * S.B.r 0) = 0) :
    pairing G (ordered G S.direct) (ordered G T.direct) = 0 := by
  have hp : wz*S.direct*rev T.direct ∈ four a b (4*a) (4*b) (2*a+2*b) (2*a+2*b) := by
    rw [mul_assoc]
    apply span_mul wz_mem (direct_prod (bound_direct hs) (bound_direct ht))
    intros; omega
  have e : rev (wz*S.direct*rev T.direct) = wz*T.direct*rev S.direct := by
    rw [rev,map_mul,map_mul,← rev,← rev,← rev,rev_wz,rev_rev]
    ring
  rw [← R_pair,mask_rule G hp ⟨eta*S.direct*rev T.direct,by unfold wz xi eta;ring⟩,
    e,mixed_iso hs ht h,mixed_iso ht hs g,add_zero]

end
end Harborth.OddGrid.Slot
end

/-! ### Complement -/
section
namespace Harborth.OddGrid.Slot
open Finset Harborth.Upper MvPolynomial
open Harborth.Common (weight)
open Harborth.OddGrid.Mixed (entry)
noncomputable section
variable {a b : ℕ} (G : B1 a b 1)

theorem complement : col G + (fun p q => col G q p) = deltaY + diagK := by
  funext p q
  by_cases hy : p.2 = q.2
  · by_cases hx : p.1 = q.1
    · obtain rfl := Prod.ext hx hy
      simp [deltaY,col,diagK,CharTwo.add_self_eq_zero]
    have z := G.adj (.inl p) (.inl q) (by simp [ne_of_apply_ne Prod.fst hx])
      (by simp [Independent,ends,hy])
    simp only [Pi.add_apply,deltaY,col,diagK,hy,hx,Ne.symm hx,ne_eq,not_false_eq_true,
      and_self,if_true,ne_of_apply_ne Prod.fst hx,if_false,add_zero,rect,entry,← map_add,z,map_one]
  simp [deltaY,col,diagK,hy,Ne.symm hy,ne_of_apply_ne Prod.snd hy]

theorem complement_col {f : Poly a b}
    (h : f ∈ span a b (fun x _ s _ => x+s < 4*a)) :
    fold (col G) (f + rev f) = fold diagK f := by
  have z : fold deltaY f = 0 := by
    apply fold_span h
    intro i j k l h
    by_cases hi : i < 2*a
    · exact freeX _ hi (by intros; rfl)
    exact freeS _ (by omega) (by intros; rfl)
  rw [map_add,← fold_rev,← fold_add,complement,fold_add,z,zero_add]

theorem fold_diag (f : Poly a b) :
    fold diagK f = ∑ p : O a, ∑ q : O b, (weight x p * weight y q)^2 * atPair (p,q) (p,q) f := by
  simp [fold_apply,diagK,mul_ite,ite_mul,Fintype.sum_prod_type,wt,pow_two]

theorem col_same {f g : Poly a b} (h : ∀ p q r, atPair (p,q) (r,q) f = atPair (p,q) (r,q) g) :
    fold (col G) f = fold (col G) g := by
  rw [fold_apply,fold_apply]
  refine sum_congr rfl fun ⟨p,q⟩ _ => sum_congr rfl fun ⟨r,s⟩ _ => ?_
  by_cases e : q = s
  · subst s; rw [h]
  simp [col,e]

end
end Harborth.OddGrid.Slot
end

/-! ### Deriv -/
section
namespace Harborth.OddGrid.Slot
open Finset Harborth.Brackets Harborth.Tournaments
open Harborth.Common (velocity variableNode weight Velocity)
open Harborth.Common.Ordered (velocity_mul weight_nonzero)
noncomputable section
variable {a b : ℕ}

theorem extract (f : Grid a b → K a b)
    (h : ∑ p : O a, ∑ q : O b, (weight x p * weight y q * f (p,q))^2 * x p * y q = 0) :
    ∀ p, f p = 0 := by
  rintro ⟨p,q⟩
  obtain ⟨D,hD⟩ := velocity (fun z : T a b ⊕ T a b => if .inl (.inl p) = z then 1 else 0)
  obtain ⟨E,hE⟩ := velocity (fun z : T a b ⊕ T a b => if .inl (.inr q) = z then 1 else 0)
  have dx (i : O a) : D (x i) = if p = i then 1 else 0 := by
    change D (variableNode (.inl (.inl i))) = _
    simp [hD]
  have dy (i : O b) : D (y i) = 0 := by
    change D (variableNode (.inl (.inr i))) = _
    simp [hD]
  have ey (i : O b) : E (y i) = if q = i then 1 else 0 := by
    change E (variableNode (.inl (.inr i))) = _
    simp [hE]
  have h₁ := congrArg D h
  simp only [map_sum,velocity_mul D,d_sq,dx,dy,mul_zero,add_zero,zero_add,mul_ite,mul_one,
    ite_mul,map_zero] at h₁
  have h₂ := congrArg E h₁
  simp only [map_sum,velocity_mul E,d_sq,ey,mul_zero,add_zero,zero_add,
    apply_ite E,mul_ite,mul_one,ite_mul,map_zero] at h₂
  simpa [weight_nonzero xin,weight_nonzero yin] using h₂

end
end Harborth.OddGrid.Slot
end

/-! ### DiagGrid -/
section
open Harborth.EvenGrid (recover)
namespace Harborth.OddGrid.Slot
open Finset MvPolynomial
noncomputable section
variable {a b : ℕ} {f : Poly a b}

def onGrid (a b : ℕ) := span a b (fun i j k l => i+k ≤ 2*a ∧ j+l ≤ 2*b)

theorem diag_repr (h : f ∈ onGrid a b) : ∃ c : O a → O b → K a b,
    diag f = ∑ i, ∑ j, c i j • mono i.val j.val 0 0 := by
  unfold onGrid at h
  induction h using Submodule.span_induction with
  | mem _ e =>
    obtain ⟨i,j,k,l,⟨hi,hj⟩,rfl⟩ := e
    let p : O a := ⟨i+k,by omega⟩
    let q : O b := ⟨j+l,by omega⟩
    refine ⟨fun x y => if p=x then if q=y then 1 else 0 else 0,?_⟩
    simp [diag,mono,rename_X,ite_smul,p,q,pow_add]
    ring
  | zero => exact ⟨0,by simp [diag]⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨c,hc⟩ := ha
    obtain ⟨d,hd⟩ := hb
    refine ⟨c+d,?_⟩
    simp only [diag,map_add] at *
    rw [hc,hd]
    simp only [Pi.add_apply,add_smul,sum_add_distrib]
  | smul s _ _ ha =>
    obtain ⟨c,hc⟩ := ha
    refine ⟨s • c,?_⟩
    simp only [diag,map_smul] at *
    rw [hc]
    simp [smul_sum,mul_smul]

theorem diag_pair (p q : Grid a b) (f : Poly a b) :
    atPair p q (diag f) = atPair p p f := by
  simp only [atPair,AlgHom.toLinearMap_apply,diag,aeval_rename]
  congr 2
  funext i
  fin_cases i <;> rfl

theorem diag_of_grid (hf : f ∈ onGrid a b) (hz : ∀ p, atPair p p f = 0) : diag f = 0 := by
  obtain ⟨c,hc⟩ := diag_repr hf
  have g (p : O a) (q : O b) : ∑ i : O a, (∑ j : O b, c i j * y q^j.val) * x p ^ i.val = 0 := by
    rw [← hz (p,q),← diag_pair _ (p,q),hc]
    simp only [map_sum,map_smul,smul_eq_mul,at_mono,sum_mul,pow_zero,mul_one]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have cx (q : O b) := recover (xin (a:=a) (h:=b)) (m:=2*a+1) (by simp [O])
    (fun i => ∑ j : O b, c i j * y q ^ j.val) (fun p => g p q)
  have cy (i : O a) : c i = 0 := recover (yin (a:=a) (h:=b)) (by simp [O]) (c i)
    (fun q => congrFun (cx q) i)
  simp [hc,cy]

end
end Harborth.OddGrid.Slot
end

/-! ### DiagR -/
section
namespace Harborth.OddGrid.Slot
open Finset MvPolynomial
open Harborth.Common (weight)
noncomputable section
variable {a b : ℕ} (G : B1 a b 1) {f : Poly a b}

theorem at_xi (p q : Grid a b) : atPair p q xi = x p.1 + x q.1 := by simp [atPair,xi]

theorem at_X₀ (p q : Grid a b) : atPair p q (X 0) = x p.1 := by simp [atPair]
theorem at_X₁ (p q : Grid a b) : atPair p q (X 1) = y p.2 := by simp [atPair]
theorem at_X₂ (p q : Grid a b) : atPair p q (X 2) = x q.1 := by simp [atPair]

theorem diag_R (hf : f ∈ directed a b) (hz : ordered G f = 0) :
    R G (xi * X 1 * (f * rev f)) =
    ∑ p : O a, ∑ q : O b, (weight x p * weight y q * atPair (p,q) (p,q) f)^2 * x p * y q := by
  let t : Poly a b := X 0 * X 1 * (f * rev f)
  have h : t ∈ span a b (fun i _ k _ => i+k < 4*a) := by
    unfold t
    rw [show (X 0 * X 1 : Poly a b) = mono 1 1 0 0 by simp [mono]]
    apply mono_span _ _ _ _ (direct_prod hf hf)
    intros; omega
  have hv : ordered G (xi * X 1 * (f * rev f)) = 0 := by
    rw [mul_comm]
    exact ordered_mul G (ordered_mul G hz _) _
  rw [R_col G hv ⟨X 1 * (f * rev f),by ring⟩]
  refine Eq.trans (col_same G (g:=t+rev t) ?_) ?_
  · intro p q r
    simp only [t,map_add,rev_at,at_mul,at_X₀,at_X₁,at_xi]; ring
  rw [complement_col G h,fold_diag]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  simp only [t,at_mul,at_X₀,at_X₁,rev_at]
  ring

theorem xiY_mem : (xi * X 1 : Poly a b) ∈ span a b
    (fun i j k l => i+k ≤ 1 ∧ j+l ≤ 1 ∧ i+l ≤ 1 ∧ j+k ≤ 2) := by
  rw [show (xi * X 1 : Poly a b) = mono 1 1 0 0 + mono 0 1 1 0 by simp [xi,mono]; ring]
  exact Submodule.add_mem _ (mono_mem (by decide)) (mono_mem (by decide))

theorem diag_mask (hf : f ∈ directed a b) :
    R G (xi * X 1 * (f * rev f)) = M G (wz * f * rev f) := by
  have hp : xi * X 1 * (f * rev f) ∈ four a b (4*a) (4*b) (2*a+2*b) (2*a+2*b) := by
    apply span_mul xiY_mem (direct_prod hf hf)
    intros; omega
  rw [mask_rule G hp ⟨X 1 * (f * rev f),by ring⟩,← map_add]
  congr 1
  have rr (f g : Poly a b) : rev (f*g) = rev f * rev g := map_mul (rename flip) _ _
  rw [rr,rr,rr,rev_rev]
  have hxi : rev (xi : Poly a b) = xi := by simp [xi,rev,flip,rename_X,add_comm]
  have hy : rev (X 1 : Poly a b) = X 3 := by simp [rev,flip,rename_X]
  rw [hxi,hy]
  unfold xi wz; ring

end
end Harborth.OddGrid.Slot
end

/-! ### Space -/
section
namespace Harborth.OddGrid.Slot
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {S : System a b}

theorem diag_direct (hs : Lift G S) (hm : M G (wz * S.A.r 0 * S.B.r 0) = 0)
    (hz : ordered G S.direct = 0) : diag S.direct = 0 := by
  have h := (diag_R G (bound_direct hs) hz).symm.trans
    ((diag_mask G (bound_direct hs)).trans (mixed_iso hs hs hm))
  apply diag_of_grid _ (extract (fun p => atPair p p S.direct) h)
  refine span_mono ?_ (bound_direct hs)
  intros; omega

end
end Harborth.OddGrid.Slot
end
