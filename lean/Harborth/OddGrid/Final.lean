import Harborth.OddGrid.First
import Harborth.OddGrid.Swap
import Harborth.OddGrid.Residue
import Harborth.OddGrid.Completion

/-!
# Injectivity for an odd grid: Final
Paper: Section `sec:odd`, Proposition `prop:inj`.
Parts: DeficitCut, DeficitEdges, DeficitScalar, DeficitSplit, DeficitFinal, .... Main result:
`First.first`, the injectivity that gives the first inequality on one odd grid (`thm:first`).
-/

/-! ### DeficitCut -/
section
namespace Harborth.OddGrid.Slot.Transfer.Deficit
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {S : System a b}
variable {i u w j k : ℕ} {f : Poly a b}

def cut : Poly a b →ₗ[K a b] Poly a b :=
  onMono fun x y s t => if s=a then mono x y (s-1) t else 0

def boundary : Poly a b →ₗ[K a b] Poly a b :=
  onMono fun x y s t => if s=a then mono x y s t else 0

theorem cut_coe (ha : 2 ≤ a) (f : Poly a b) : boundary f = X 2 * cut f := by
  induction f using by_mono with
  | h x y s t =>
    rw [boundary,cut,onMono_apply,onMono_apply]
    split
    next e =>
      have h : (X 2 : Poly a b)^s = X 2 * X 2 ^ (s-1) := by
        rw [← pow_succ',Nat.sub_add_cancel (by omega)]
      unfold mono
      rw [h]; ring
    rw [mul_zero]
  | z => simp
  | add f g h k => rw [map_add,map_add,h,k,mul_add]
  | scale c f h => rw [map_smul,map_smul,h,mul_smul_comm]

theorem cut_mem (H : Lift G S ∨ Central G S) (j : ℕ) :
    cut (e S j) ∈ span a b (fun _ _ s t => s<a ∧ t<b) := by
  unfold e
  rw [map_add]
  apply Submodule.add_mem
  · apply span_map cut (A_mem H j)
    intro x y s t h
    rw [cut,onMono_apply,if_neg h.2.2.2.1.ne]
    exact Submodule.zero_mem _
  · apply span_map cut (B_mem H j)
    intro x y s t h
    rw [cut,onMono_apply]
    unfold shapeB at h
    split
    · exact mono_mem (by omega)
    exact Submodule.zero_mem _

theorem bottom (H : Lift G S ∨ Central G S) (j : ℕ) :
    e S j + boundary (e S j) ∈ span a b (fun _ _ s t => s<a ∧ t≤b) := by
  have m : e S j ∈ span a b (fun _ _ s t => s≤a ∧ t≤b) :=
    span_mono (fun _ _ _ _ h => h.2) (e_mem H j)
  refine span_map (Q:=fun _ _ s t => s<a ∧ t≤b) (LinearMap.id + boundary) m ?_
  intro x y s t h
  change mono x y s t + boundary (mono x y s t) ∈ _
  rw [boundary,onMono_apply]
  split
  · rw [CharTwo.add_self_eq_zero]; exact Submodule.zero_mem _
  · rw [add_zero]; exact mono_mem (by omega)

def err (G : B1 a b 1) (S : System a b) (u w j k : ℕ) :=
  M G (xi * e S j * (L u w * cut (e S k)))

theorem high_only (H : Lift G S ∨ Central G S) (u w j k : ℕ) :
    err G S u w j k = M G (xi * boundary (e S j) * (L u w * cut (e S k))) := by
  apply CharTwo.add_eq_zero.mp
  rw [err,← map_add,← add_mul,← mul_add]
  have h : xi * (e S j + boundary (e S j)) ∈ span a b (fun _ _ s t => s≤a ∧ t≤b) :=
    span_mul xi_mem (bottom H j) (by intros; omega)
  have r : L u w * cut (e S k) ∈ span a b (fun _ _ s t => s<a ∧ t<b) :=
    shift_mem (cut_mem H k) (by intros; omega)
  exact free_target G (span_mul h r (by intros; omega))

theorem err_sym (ha : 2 ≤ a) (H : Lift G S ∨ Central G S) (u w j k : ℕ) :
    err G S u w j k = err G S u w k j := by
  rw [high_only H u w j k,high_only H u w k j,cut_coe ha,cut_coe ha]
  apply congrArg (M G)
  ring

end
end Harborth.OddGrid.Slot.Transfer.Deficit
end

/-! ### DeficitEdges -/
section
namespace Harborth.OddGrid.Slot.Transfer.Deficit
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ} (G : B1 a b 1) (S : System a b)
variable {i u w j k : ℕ} {f : Poly a b}

def left (i u w j k : ℕ) := mark (a:=a) (b:=b) fun x s n =>
  if u+1=i ∧ x+k=a ∧ s+1=a then phi G S (cap a b j (n+2*w+1)) else 0

def right (i u w j k : ℕ) := mark (a:=a) (b:=b) fun x s n =>
  if u+1=i ∧ x+k+1=a ∧ s=a then phi G S (cap a b j (n+2*w)) else 0

theorem left_v (H : Lift G S ∨ Central G S) :
    left G S i u w j k (v * S.r (k+1)) = 0 := by
  have h := r_mem H (k+1)
  generalize S.r (k+1) = p at h ⊢
  induction h using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨x,y,s,t,h,rfl⟩ := hm
    rw [left,show (v : Poly a b) = mono 0 0 1 1 by simp [mono,v],mono_mul,mark_mono]
    unfold shape at h
    rw [if_neg (by omega)]
  | zero => simp
  | add _ _ _ _ g h => rw [mul_add,map_add,g,h,zero_add]
  | smul c _ _ g => rw [mul_smul_comm,map_smul,g,smul_zero]

theorem left_e (H : Lift G S ∨ Central G S) :
    left G S i u w j k (e S k) = left G S i u w j k (S.r k) := by
  rw [recurs S k,map_add,left_v G S H,add_zero]

theorem right_v :
    right G S i u w j k (v * f) = left G S i u w j (k+1) f := by
  induction f using by_mono with
  | h x y s t =>
    rw [right,left,show (v : Poly a b) = mono 0 0 1 1 by simp [mono,v],mono_mul,
      mark_mono,mark_mono]
    rw [show 0+x+k+1=x+(k+1) by omega,show 1+s=s+1 by omega,
      show 0+y+(1+t)+2*w=y+t+2*w+1 by omega]
  | z => simp
  | add _ _ h g => rw [mul_add,map_add,h,g,map_add]
  | scale c _ h => rw [mul_smul_comm,map_smul,h,map_smul]

theorem right_zero (ha : 2 ≤ a) (H : Lift G S ∨ Central G S) (hy : eta ∣ S.J) :
    right G S i u w j k (S.r k) = 0 := by
  unfold right
  rw [← mark_py]
  apply LinearMap.mem_ker.mp
  refine Submodule.span_le.mpr ?_ (py_mem H hy ha k)
  rintro _ ⟨x,y,s,t,h,rfl⟩
  apply LinearMap.mem_ker.mpr
  rw [mark_mono,if_neg (by omega)]

theorem right_e (ha : 2 ≤ a) (H : Lift G S ∨ Central G S) (hy : eta ∣ S.J) :
    right G S i u w j k (e S k) = left G S i u w j (k+1) (S.r (k+1)) := by
  have h := right_zero (i:=i) (u:=u) (w:=w) (j:=j) (k:=k) G S ha H hy
  rw [recurs S k,map_add,right_v,CharTwo.add_eq_zero] at h
  exact h

theorem left_zero (H : Lift G S ∨ Central G S) :
    left G S i u w j 0 (S.r 0) = 0 := by
  apply LinearMap.mem_ker.mp
  refine Submodule.span_le.mpr ?_ (r_mem H 0)
  rintro _ ⟨x,y,s,t,h,rfl⟩
  unfold shape at h
  apply LinearMap.mem_ker.mpr
  rw [left,mark_mono,if_neg (by omega)]

end
end Harborth.OddGrid.Slot.Transfer.Deficit
end

/-! ### DeficitScalar -/
section
namespace Harborth.OddGrid.Slot.Transfer.Deficit
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {S : System a b}
variable {i u w j k : ℕ} {f : Poly a b}
set_option maxHeartbeats 500000

structure Data (G : B1 a b 1) (S : System a b) (i u w : ℕ) : Prop where
  ha : 2 ≤ a
  hb : 2 ≤ b
  H : Lift G S ∨ Central G S
  kill : ∀ q, high a b i u w q → phi G S q = 0
  hu : u < i
  hw : w < i
  pos : 0 < w

theorem scalar (h : Data G S i u w) (hj : j+k=2*i)
    {x y s t : ℕ} (hx : x+k ≤ a) (hy : y+k ≤ b) (hs : s<a) (ht : t≤b)
    (hn : k < 2 → k+y+t ≥ 1) :
    F G S j (L u w * mono x y s t) =
      if u+1=i ∧ x+k=a ∧ s+1=a then
        phi G S (cap a b j (y+t+2*w)) else 0 := by
  obtain ⟨ha,hb,H,kill,hu,hw,pos⟩ := h
  rw [L,mono_mul,zero_add,zero_add]
  change phi G S ⟨j,2*u+x,2*w+y,s,t⟩ = _
  rw [collapse_value hb H kill (j:=0) (by omega) (by omega) (by unfold box; omega)
    (by omega) (by omega) (by intro he; omega)]
  split
  next h =>
    rw [if_pos (by omega),collapse,show a-1-s=0 by omega,add_zero,add_zero,
      show 2*w+y+t=y+t+2*w by omega]
  rw [if_neg (by omega)]

end
end Harborth.OddGrid.Slot.Transfer.Deficit
end

/-! ### DeficitSplit -/
section
namespace Harborth.OddGrid.Slot.Transfer.Deficit
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {S : System a b}
variable {i u w j k : ℕ} {f : Poly a b}

def extra (G : B1 a b 1) (S : System a b) (j u w : ℕ) (f : Poly a b) :=
  M G (xi * e S j * (L u w * cut f))

theorem split_A (h : Data G S i u w) (hj : j+1+k=2*i)
    (hf : f ∈ span a b (shapeA a b k)) :
    F G S (j+1) (L u w * (X 1 * f)) = left G S i u w (j+1) k f +
      right G S i u w j k f + extra G S j u w f := by
  induction hf using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨x,y,s,t,hf,rfl⟩ := hm
    unfold shapeA at hf
    rw [extra,cut,onMono_apply,if_neg (by omega),mul_zero,mul_zero,map_zero,add_zero,
      right,mark_mono,if_neg (by omega),add_zero,left,mark_mono,
      show (X 1 : Poly a b) = mono 0 1 0 0 by simp [mono],mono_mul,
      scalar h hj (by omega) (by omega) (by omega) (by omega) (by omega),
      show 1+y+(0+t)+2*w=y+t+2*w+1 by omega,zero_add,zero_add]
  | zero => simp [F,extra]
  | add f g _ _ r s =>
    simp only [F,extra,map_add,mul_add] at *
    rw [r,s]; abel
  | smul c f _ r =>
    simp only [F,extra,map_smul,mul_smul_comm,← smul_add] at *
    rw [r]

theorem pull (G : B1 a b 1) (S : System a b) (j : ℕ) (f : Poly a b) :
    F G S (j+1) (v*f) = F G S j f + M G (xi * e S j * f) := by
  rw [F,F,recurs S j,mul_add,add_mul,map_add,add_comm _ (M G _),← add_assoc,
    CharTwo.add_self_eq_zero,zero_add]
  apply congrArg (M G)
  ring

theorem split_B (h : Data G S i u w) (hj : j+1+k=2*i)
    (hf : f ∈ span a b (shapeB a b k)) :
    F G S (j+1) (L u w * (X 3 * f)) = left G S i u w (j+1) k f +
      right G S i u w j k f + extra G S j u w f := by
  induction hf using Submodule.span_induction with
  | mem _ hm =>
    obtain ⟨x,y,s,t,hf,rfl⟩ := hm
    unfold shapeB at hf
    have ha := h.ha
    rw [left,mark_mono,if_neg (by omega),zero_add,right,mark_mono,extra,cut,onMono_apply]
    by_cases e : s=a
    · rw [if_pos e,show L u w * (X 3 * mono x y s t : Poly a b) =
        v * (L u w * mono x y (s-1) t) by
          have eq : (X 2 : Poly a b)^s = X 2 * X 2 ^ (s-1) := by
            rw [← pow_succ',Nat.sub_add_cancel (by omega)]
          unfold v mono; rw [eq]; ring,
        pull,scalar h (k:=k+1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
        show x+(k+1)=x+k+1 by omega,show s-1+1=s by omega]
    · rw [if_neg e,if_neg (by omega),mul_zero,mul_zero,map_zero,add_zero,
        show (X 3 : Poly a b) = mono 0 0 0 1 by simp [mono],mono_mul,
        scalar h hj (by omega) (by omega) (by omega) (by omega) (by omega),if_neg (by omega)]
  | zero => simp [F,extra]
  | add f g _ _ r s =>
    simp only [F,extra,map_add,mul_add] at *
    rw [r,s]; abel
  | smul c f _ r =>
    simp only [F,extra,map_smul,mul_smul_comm,← smul_add] at *
    rw [r]

end
end Harborth.OddGrid.Slot.Transfer.Deficit
end

/-! ### DeficitFinal -/
section
namespace Harborth.OddGrid.Slot.Transfer.Deficit
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {S : System a b}
variable {i u w j k : ℕ} {f : Poly a b}

theorem level (h : Data G S i u w) (hy : eta ∣ S.J) (hj : j+1+k=2*i) :
    F G S (j+1) (L u w * d S k) =
      left G S i u w (j+1) k (S.r k) + left G S i u w j (k+1) (S.r (k+1)) + err G S u w j k := by
  rw [← left_e G S h.H,← right_e G S h.ha h.H hy]
  have p := congrArg₂ (· + ·) (split_A h hj (A_mem h.H k)) (split_B h hj (B_mem h.H k))
  simp only [F,d,e,map_add,mul_add,extra,err] at *
  rw [p]
  abel

theorem endpoint (G : B1 a b 1) (S : System a b) (i u w : ℕ) (f : Poly a b) :
    left G S i u w 0 (2*i) f = peak G S i u w f := by
  induction f using by_mono with
  | h x y s t =>
    rw [left,mark_mono,peak,onMono_apply]
    split
    · rfl
    simp [F]
  | z => simp [peak,F]
  | add f g h k =>
    simp only [peak,F,map_add,mul_add] at *
    rw [h,k]
  | scale c f h =>
    simp only [peak,F,map_smul,mul_smul_comm] at *
    rw [h]

theorem telescope {Z : Type} [CommRing Z] [CharP Z 2] (f : ℕ → Z) (n : ℕ) :
    ∑ j ∈ range n, (f (j+1) + f j) = f 0 + f n := by
  induction n with
  | zero => rw [CharTwo.add_self_eq_zero]; simp
  | succ n h =>
    rw [sum_range_succ,h,add_assoc,add_comm (f (n+1)),← add_assoc (f n),
      CharTwo.add_self_eq_zero,zero_add]

theorem sum_goal : SumGoal := by
  intro a b ha hb G S hs first i u w _ hu pos hw kill
  let f (j : ℕ) := left G S i u w j (2*i-j) (S.r (2*i-j))
  have h : Data G S i u w := ⟨ha,hb,hs.kind,kill,hu,hw,pos⟩
  have t : ∑ j ∈ range (2*i), err G S u w j (2*i-(j+1)) = 0 := by
    apply mirror
    intro j k h
    rw [show 2*i-(j+1)=k by omega,show 2*i-(k+1)=j by omega]
    exact err_sym ha hs.kind u w j k
  calc
    _ = ∑ j ∈ range (2*i), (f (j+1) + f j + err G S u w j (2*i-(j+1))) := by
      refine sum_congr rfl fun j hj => ?_
      have m := mem_range.mp hj
      rw [level h first.1 (by omega)]
      unfold f
      rw [show 2*i-(j+1)+1=2*i-j by omega]
    _ = _ := by
      rw [sum_add_distrib,t,telescope,add_zero]
      unfold f
      rw [Nat.sub_self,left_zero G S hs.kind,add_zero,Nat.sub_zero,endpoint]

end
end Harborth.OddGrid.Slot.Transfer.Deficit
end

/-! ### TransferFinal -/
section
namespace Harborth.OddGrid.Slot.Transfer

theorem of_first (h : First.Goal) : TransferGoal :=
  transfer h mask direct Deficit.sum_goal reflected

end Harborth.OddGrid.Slot.Transfer
end

/-! ### FirstFinal -/
section
namespace Harborth.OddGrid.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b r j m n u v' : ℕ} {G : B1 a b 1} {S : System a b}
variable {f g : Poly a b}

theorem move (ha : 2 ≤ a) (hb : 2 ≤ b) (H : Lift G S ∨ Central G S) : Move H := by
  intro r f p
  have k : f ∈ span a b (permitted G S) := by
    apply span_mono _ p
    intro x y s t e
    unfold permitted
    exact ⟨by omega,by omega,by omega,by omega,fun _ => ⟨e.1,e.2.1⟩,
      fun l => ⟨e.1,e.2.1,e.2.2.2.2 l⟩⟩
  have d : f ∈ span a b (rectB (a-1) b (a-1) b) :=
    span_mono (by unfold rectB; intros; omega) p
  have z : xi * (rho f + rev f) ∈ span a b (full a b) := by
    have m : rho f ∈ span a b (rectB (a-1) b (a-1) b) := by
      apply span_map rho.toLinearMap d
      intro x y s t e
      rw [AlgHom.toLinearMap_apply,rho_mono]
      exact mono_mem (by unfold rectB at *; omega)
    exact span_mul xi_mem (Submodule.add_mem _ m (span_rev d (by unfold rectB; intros; omega)))
      (by unfold rectB full; intros; omega)
  have w : eta ∣ rho f + rev f := by
    simpa only [map_add,py_rho_base,py_rev,CharTwo.add_self_eq_zero,add_zero] using py_dvd (rho f + rev f)
  have e := total_free H (r+1) z (mul_dvd_mul (dvd_refl (xi : Poly a b)) w)
  rw [← sym,diff_total H ha hb _ k,diff_B_inner H _ d ha,add_zero,test,test,sym]
  apply CharTwo.add_eq_zero.mp
  rw [← map_add,← mul_add,add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,add_comm (rev f)]
  rw [mul_comm xi,mul_assoc]
  exact e

theorem cancel {k : Type} [CommRing k] [CharP k 2] (a b c d e : k) :
    a + b + c + (d+a+(b+c+e)+(e+0)) = d := by
  rw [show a + b + c + (d+a+(b+c+e)+(e+0)) =
    d + ((a+a)+(b+b)+(c+c)+(e+e)+0) by ac_rfl]
  simp [CharTwo.add_self_eq_zero]

theorem squares (ha : 2 ≤ a) (hb : 2 ≤ b) (P : Prepared G S) : Squares P.kind := by
  intro j h hd
  have c (i : ℕ) :
      ∑ r ∈ range (2*i), M G (X 1 * coeffs S.B r * coeffs S.B (2*i-(r+1))) = 0 := by
    apply mirror
    intro p q e
    rw [show 2*i-(p+1)=q by omega,show 2*i-(q+1)=p by omega]
    congr 1
    ac_rfl
  rw [First.Square,expansion P (move ha hb P.kind) j h hd,First.mask P (by omega)]
  have corr := correction P.kind ha hb
  unfold sym at corr
  simp only [corr,sum_add_distrib]
  rw [First.direct P.kind (by omega),First.reflected P.kind,c,cancel]

theorem first : Goal := by
  intro a b ha hb G S P
  exact conclude P (alternation P.kind) (squares ha hb P)

theorem transfer : TransferGoal := Transfer.of_first first

end
end Harborth.OddGrid.Slot.First
end

/-! ### Symmetric -/
section
namespace Harborth.OddGrid.Slot
open MvPolynomial
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {S : System a b}

theorem rev_add (f g : Poly a b) : rev (f+g) = rev f + rev g := map_add (rename flip) _ _
theorem rev_mul (f g : Poly a b) : rev (f*g) = rev f * rev g := map_mul (rename flip) _ _
theorem diag_add (f g : Poly a b) : diag (f+g) = diag f + diag g :=
  map_add (rename ![0,1,0,1]) _ _

theorem direct_sum (S : System a b) : S.direct + rev S.direct = S.J := by
  rw [System.direct,System.J,System.r,rev_add,rev_add,rev_rev]
  ac_rfl

theorem diag_J (S : System a b) : diag S.J = 0 := by
  rw [System.J,diag_add,diag_rev,CharTwo.add_self_eq_zero]

theorem symmetric_half (hs : Lift G S) (hr : rev S.direct = S.direct) (hd : diag S.direct = 0) :
    ∃ p ∈ central a b, S.direct = (correct S p).J := by
  have sym : rev (S.r 0) = S.r 0 := by
    apply CharTwo.add_eq_zero.mp
    rw [add_comm,← System.J,← direct_sum,hr,CharTwo.add_self_eq_zero]
  have cen : S.r 0 ∈ central a b := by
    have h : S.r 0 ∈ span a b (fun i j _ _ => i < a ∧ j < b) :=
      Submodule.add_mem _ (span_mono (fun _ _ _ _ e => ⟨e.1,e.2.1⟩) (boundA hs 0))
        (span_mono (fun _ _ _ _ e => ⟨e.1,e.2.1⟩) (boundB hs 0))
    have g : rev (S.r 0) ∈ span a b (fun _ _ i j => i < a ∧ j < b) :=
      span_rev h (by intros; assumption)
    rw [sym] at g
    exact span_mono (by intros; tauto) (span_both h g)
  rw [System.direct,diag_add,diag_rev,← diag_add] at hd
  obtain ⟨p,hp,eq⟩ := half_central cen sym hd
  refine ⟨p,hp,?_⟩
  rw [correct_J,← eq,← sym,System.r,rev_add,System.direct,
    add_assoc,← add_assoc (rev (S.A.r 0)),CharTwo.add_self_eq_zero,zero_add]

end
end Harborth.OddGrid.Slot
end

/-! ### SquareCol -/
section
namespace Harborth.OddGrid.Slot
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {S : System a b}

def squared (a b : ℕ) := span a b (fun x y s t =>
  x+s+1 < 4*a ∧ y+t+1 < 4*b ∧ x+t+1 < 2*a+2*b ∧ y+s+2 < 2*a+2*b)

theorem square_col {P J : Poly a b} (hp : P ∈ squared a b)
    (hz : ordered G P = 0) (hd : diag P = 0) (hj : J^2 = P + rev P) :
    fold (col G) (X 2 * X 1 * J^2) = M G (xi * X 1 * P + xi * X 3 * rev P) := by
  let t : Poly a b := X 0 * X 1 * P
  have ht : t ∈ span a b (fun x _ s _ => x+s < 4*a) := by
    unfold t
    rw [show (X 0 * X 1 : Poly a b) = mono 1 1 0 0 by simp [mono]]
    apply mono_span _ _ _ _ hp
    intros; omega
  have h0 : fold (col G) (t + rev t) = 0 := by
    rw [complement_col G ht,fold_diag]
    refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
    unfold t
    rw [at_mul,← diag_pair _ (p,q) P,hd,map_zero,mul_zero,mul_zero]
  have hc : fold (col G) (X 2 * X 1 * J^2 + xi * X 1 * P) = fold (col G) (t + rev t) := by
    apply col_same
    intro p q r
    rw [hj]
    simp only [t,map_add,rev_at,at_mul,at_X₀,at_X₁,at_X₂,at_xi]
    ring_nf
    simp [show (2:K a b) = 0 by simpa using CharP.cast_eq_zero (K a b) 2]
  have hm : xi * X 1 * P ∈ four a b (4*a) (4*b) (2*a+2*b) (2*a+2*b) := by
    apply span_mul xiY_mem hp
    intros; omega
  have hv : ordered G (xi * X 1 * P) = 0 := by rw [mul_comm]; exact ordered_mul G hz _
  have hx : xi ∣ (xi * X 1 * P) := ⟨X 1 * P,by ring⟩
  rw [map_add,h0,CharTwo.add_eq_zero,← R_col G hv hx,mask_rule G hm hx,← map_add] at hc
  rw [rev_mul,rev_mul,show rev (xi : Poly a b) = xi by simp [rev,xi,flip,rename_X,add_comm],
    show rev (X 1 : Poly a b) = X 3 by simp [rev,flip,rename_X]] at hc
  exact hc

end
end Harborth.OddGrid.Slot
end

/-! ### StartDirect -/
section
namespace Harborth.OddGrid.Slot
open MvPolynomial
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {S : System a b}

def source (a b : ℕ) := span a b fun x y _ _ => x < a ∧ y < b

theorem properties (hs : Lift G S ∨ Central G S) :
    S.direct ∈ directed a b ∧ S.A.r 0 ∈ source a b ∧ S.B.r 0 ∈ source a b := by
  rcases hs with h|h
  · exact ⟨bound_direct h,span_mono (fun _ _ _ _ u => ⟨u.1,u.2.1⟩) (boundA h 0),
      span_mono (fun _ _ _ _ u => ⟨u.1,u.2.1⟩) (boundB h 0)⟩
  rw [System.direct,nilB h,show rev (0 : Poly a b) = 0 by simp [rev],add_zero]
  refine ⟨span_mono ?_ (boundC h 0),span_mono (fun _ _ _ _ u => ⟨u.1,u.2.1⟩) (boundC h 0),
    Submodule.zero_mem _⟩
  unfold tailC; intros; omega

theorem rev_square_free {f c : Poly a b} (hf : f ∈ source a b)
    (hc : c ∈ span a b (fun _ _ s t => s ≤ 1 ∧ t ≤ 1)) :
    M G (c * (rev f)^2) = 0 := by
  have r := span_rev (Q:=fun _ _ s t => s<a ∧ t<b) hf (by intros; assumption)
  rw [pow_two]
  apply free_target
  have z := span_mul (R:=fun _ _ s t => s+1 < 2*a ∧ t+1 < 2*b) r r (by intros; omega)
  exact span_mul hc z (by intros; omega)

theorem direct_sq (hs : Lift G S ∨ Central G S) :
    M G (xi * X 1 * S.direct^2 + xi * X 3 * rev (S.direct^2)) =
    M G (xi * X 1 * (S.A.r 0)^2 + xi * X 3 * (S.B.r 0)^2) := by
  obtain ⟨_,ha,hb⟩ := properties hs
  have f : M G (xi * X 1 * (rev (S.B.r 0))^2) = 0 :=
    rev_square_free hb (span_mono (by intros; omega) xiY_mem)
  have g : M G (xi * X 3 * (rev (S.A.r 0))^2) = 0 := by
    apply rev_square_free ha
    rw [show (xi * X 3 : Poly a b) = mono 1 0 0 1 + mono 0 0 1 1 by simp [xi,mono];ring]
    exact Submodule.add_mem _ (mono_mem (by decide)) (mono_mem (by decide))
  rw [System.direct,show ∀ t : Poly a b, rev (t^2) = (rev t)^2 from fun _ => map_pow (rename flip) _ _,
    rev_add,rev_rev,CharTwo.add_sq,CharTwo.add_sq,mul_add,mul_add (xi * X 3),
    map_add,map_add,map_add,f,g,zero_add,add_zero,map_add]

theorem start_direct (hs : Lift G S ∨ Central G S)
    (hz : ordered G S.direct = 0) (hd : diag S.direct = 0) : StartX G S := by
  apply First.start_of_square hs
  rw [← direct_sq hs]
  apply square_col
  · rw [pow_two]
    have u := (properties hs).1
    apply span_mul u u
    intros; omega
  · rw [pow_two]; exact ordered_mul G hz _
  · simp only [diag,map_pow] at *
    rw [hd]; simp
  · rw [← direct_sum,CharTwo.add_sq,show ∀ t : Poly a b, rev (t^2) = (rev t)^2 from
      fun _ => map_pow (rename flip) _ _]

end
end Harborth.OddGrid.Slot
end

/-! ### StartSym -/
section
namespace Harborth.OddGrid.Slot
open MvPolynomial
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {S : System a b}

theorem rev_J (S : System a b) : rev S.J = S.J := by rw [System.J,rev_add,rev_rev,add_comm]

theorem central_iso (hs : Central G S) : M G (wz*S.direct*rev S.direct) = 0 := by
  have h := likeC hs hs (l:=0) (g:=0) (h:=0) le_rfl le_rfl
  simp only [System.direct,nilB hs,show rev (0 : Poly a b) = 0 by simp [rev],add_zero]
  simpa [mono] using h

theorem sym_mask (hm : M G (wz*S.direct*rev S.direct) = 0) :
    M G (xi * X 1 * (S.J * S.direct) + xi * X 3 * rev (S.J * S.direct)) =
      M G (xi * X 1 * S.direct^2 + xi * X 3 * rev (S.direct^2)) := by
  rw [rev_mul,rev_J,← direct_sum,show ∀ t : Poly a b, rev (t^2) = (rev t)^2 from
      fun _ => map_pow (rename flip) _ _]
  conv_rhs => rw [← add_zero (M G _),← hm,← map_add]
  congr 1
  unfold wz xi; ring

theorem start_sym (hs : Lift G S ∨ Central G S) (hz : ordered G S.J = 0)
    (hd : S.J ∈ directed a b) (hm : M G (wz*S.direct*rev S.direct) = 0) :
    StartX G S := by
  apply First.start_of_square hs
  rw [← direct_sq hs,← sym_mask hm]
  apply square_col
  · apply span_mul hd (properties hs).1
    intros; omega
  · exact ordered_mul G hz _
  · have d := diag_J S
    unfold diag at *
    rw [map_mul,d,zero_mul]
  · rw [rev_mul,rev_J,← mul_add,direct_sum,pow_two]

end
end Harborth.OddGrid.Slot
end

/-! ### StartSwap -/
section
namespace Harborth.OddGrid.Slot
open MvPolynomial Swap
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {S : System a b}

theorem direct_prepared (hs : Lift G S) (hz : ordered G S.direct = 0)
    (hd : diag S.direct = 0) : Prepared G S := by
  refine ⟨Or.inl hs,?_,start_direct (Or.inl hs) hz hd,?_⟩
  · rw [← direct_sum,map_add,hz,ordered_rev G _ hz,add_zero]
  let T : System b a := ⟨tail S.B,tail S.A⟩
  have eq : T.direct = poly (rev S.direct) := by
    rw [System.direct,System.direct,rev_add,rev_rev,map_add,poly_rev,add_comm]
    rfl
  apply startY (T:=T)
  · rw [System.r,System.r,map_add,add_comm]; rfl
  apply start_direct (Or.inl (Swap.lift hs))
  · rw [eq]; exact vanish G _ (ordered_rev G _ hz)
  rw [eq,← poly_diag,diag_rev,hd,map_zero]

theorem swap_directed (h : S.J ∈ directed a b) : poly S.J ∈ directed b a := by
  have h' : rev S.J ∈ directed a b := by rwa [rev_J]
  have z := span_rev (Q:=fun i j s t => i+s < 2*a ∧ j+t < 2*b ∧ j+s < a+b ∧ i+t < a+b-1)
    h (by intros; omega)
  rw [rev_J] at z
  apply span_poly (span_both h z)
  intros; omega

theorem sym_prepared (hs : Lift G S ∨ Central G S) (z : S.B.r 0 = 0)
    (hz : ordered G S.J = 0) (hd : S.J ∈ directed a b) : Prepared G S := by
  have hm : M G (wz*S.direct*rev S.direct) = 0 := by
    rcases hs with h|h
    · apply mixed_iso h h; rw [z,mul_zero,map_zero]
    exact central_iso h
  refine ⟨hs,hz,start_sym hs hz hd hm,?_⟩
  obtain ⟨T,ht,he,hi⟩ : ∃ T : System b a, (Lift (graph G) T ∨ Central (graph G) T) ∧
      T.r 0 = poly (S.r 0) ∧ M (graph G) (wz*T.direct*rev T.direct) = 0 := by
    rcases hs with h|h
    · have u := Swap.lift h
      refine ⟨_,Or.inl u,?_,mixed_iso u u ?_⟩
      · rw [System.r,System.r,map_add,add_comm]; rfl
      · simp [tail,z]
    · have u := Swap.central h
      refine ⟨_,Or.inr u,?_,central_iso u⟩
      rw [System.r,System.r,map_add]; rfl
  have eq : T.J = poly S.J := by rw [System.J,System.J,he,map_add,poly_rev]
  apply startY he
  apply start_sym ht _ _ hi
  · rw [eq]; exact vanish G _ hz
  · rw [eq]; exact swap_directed hd
end
end Harborth.OddGrid.Slot
end

/-! ### CentralStart -/
section
namespace Harborth.OddGrid.Slot
open MvPolynomial Finset First
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {S : System a b} {f c : Poly a b}

theorem directed_next (hf : Next G f) : f ∈ directed a b := by
  obtain ⟨S,hs,c,hc,_,rfl⟩ := hf
  rw [System.J,System.r,nilB hs,add_zero]
  apply Submodule.add_mem
  · apply Submodule.add_mem
    · exact span_mono (by unfold tailC; intros; omega) (boundC hs 0)
    · exact span_rev (boundC hs 0) (by unfold tailC; intros; omega)
  exact span_mono (by intros; omega) hc

theorem basic_add {g : Poly a b} (hf : Basic G f) (hg : Basic G g) : Basic G (f+g) := by
  intro x y s t hx hy hs ht
  rw [mul_add,add_mul,map_add,hf x y s t hx hy hs ht,hg x y s t hx hy hs ht,add_zero]

theorem basic_reversed (hs : Central G S) : Basic G (rev (S.A.r 0)) := by
  intro x y s t hx hy hs' ht
  rw [mul_assoc]
  apply pre_free
  rw [mul_comm (rev (S.A.r 0))]
  have r := span_rev (Q:=fun _ _ s t => s < a ∧ t < b) (boundC hs 0)
    (by unfold tailC; intros; omega)
  exact mono_span x y s t r (by intros; omega)

theorem basic_next (hf : Next G f) : Basic G f := by
  obtain ⟨S,hs,c,hc,_,rfl⟩ := hf
  rw [System.J,System.r,nilB hs,add_zero]
  apply basic_add
  · apply basic_add _ (basic_reversed hs)
    exact fun x y s t hx hy h ht => hs.vanA 0 _ (mono_mem ⟨hx,hy,h,ht⟩)
  exact fun x y s t _ _ h ht => central_prod hc (mono_mem ⟨h,ht⟩)

theorem diag_next_square (hf : Next G f) (hr : rev f = f) (hz : ordered G f = 0) :
    fold diagK (mono 1 1 0 0 * f^2) = M G (xi * (mono 0 1 0 0 * f^2 + mono 0 0 0 1 * f^2)) := by
  have eq := (diag_R G (directed_next hf) hz).symm.trans (diag_mask G (directed_next hf))
  rw [hr] at eq
  refine Eq.trans ?_ (eq.trans ?_)
  · rw [fold_diag]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    rw [pow_two f,at_mul,at_mul,at_mono]
    ring
  congr 1
  simp [xi,wz,mono]; ring

theorem diag_moments (hf : Next G f) (hr : rev f = f) (hz : ordered G f = 0)
    (e g h i : ℕ) (he : e ≤ a) (hg : g ≤ a) (hh : h ≤ b) (hi : i ≤ b) :
    fold diagK (mono e i g h * f) = 0 := by
  have hd : Binary (diagK (a:=a) (b:=b)) := by
    intro p q; unfold diagK; split <;> simp
  obtain ⟨V⟩ := mkOp a b he hg hh hi
  have x := V.fold_atom hd f false false
  change V.act (fold diagK (mono 1 1 0 0 * f^2)) = (fold diagK (mono e i g h * f))^2 at x
  rw [diag_next_square hf hr hz,V.right,exchange (basic_next hf) he hg hh hi,
    CharTwo.add_self_eq_zero,mul_zero,map_zero,zero_pow (by decide)] at x
  exact sq_eq_zero_iff.mp x.symm

end
end Harborth.OddGrid.Slot
end

/-! ### CentralDiag -/
section
namespace Harborth.OddGrid.Slot
open MvPolynomial Finset
open Harborth.Common (weight)
open Harborth.Common.Ordered (weight_nonzero)
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {S : System a b} {f c : Poly a b}

theorem diag_vander (hf : Next G f) (hr : rev f = f) (hz : ordered G f = 0) :
    diag f = 0 := by
  let w (p : O a) (q : O b) := (weight x p * weight y q)^2 * atPair (p,q) (p,q) f
  have e (u : O a) (v : O b) :
      ∑ p, ∑ q, w p q * y q ^ v.val * x p ^ u.val = 0 := by
    obtain ⟨i,j,h₁,h₂,h₃⟩ : ∃ i j : ℕ, i ≤ a ∧ j ≤ a ∧ u.val=i+j :=
      ⟨min a u.val,u.val-a,by omega,by omega,by omega⟩
    obtain ⟨k,l,h₄,h₅,h₆⟩ : ∃ k l : ℕ, k ≤ b ∧ l ≤ b ∧ v.val=k+l :=
      ⟨min b v.val,v.val-b,by omega,by omega,by omega⟩
    rw [← diag_moments hf hr hz i j l k h₁ h₂ h₅ h₄,fold_diag,h₃,h₆]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    rw [at_mul,at_mono,pow_add,pow_add]
    unfold w
    ring
  have d (v : O b) : (fun p => ∑ q, w p q * y q ^ v.val) = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero xin
    intro u
    simp only [sum_mul]
    exact e u v
  have g (p : O a) : w p = 0 :=
    Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero yin (fun v => congrFun (d v) p)
  refine diag_of_grid (span_mono (by intros; omega) (directed_next hf)) ?_
  rintro ⟨p,q⟩
  simpa [w,weight_nonzero xin,weight_nonzero yin] using congrFun (g p) q

theorem prepare_next (hf : Next G f) (hz : ordered G f = 0) :
    ∃ S, Prepared G S ∧ f = S.J := by
  have hr : rev f = f := by
    obtain ⟨S,_,c,_,s,rfl⟩ := hf
    rw [rev_add,rev_J,s]
  have hd := diag_vander hf hr hz
  have hq := directed_next hf
  obtain ⟨S,hs,c,hc,s,rfl⟩ := hf
  rw [diag_add,diag_J,zero_add] at hd
  obtain ⟨p,hp,ep⟩ := half_central hc s hd
  have eq : S.J + c = (correct S p).J := by
    rw [ep,correct_J,System.J,System.r,nilB hs,add_zero]
  rw [eq] at hz hq
  exact ⟨_,sym_prepared (Or.inr (correct_central hs hp)) rfl hz hq,eq⟩

end
end Harborth.OddGrid.Slot
end
