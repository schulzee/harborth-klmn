import Harborth.OneGrid.Systems.Mask
import Harborth.OddGrid.TransferDivide
import Harborth.OddGrid.First
import Harborth.OddGrid.Swap
import Harborth.OneGrid.Systems.Diag

/-!
# Injectivity for an odd grid: Residue
Paper: Section `sec:odd`, Proposition `prop:inj`.
Parts: Correct, TransferGrade, TransferDirect, TransferMask, TransferCap, TransferShadow,
TransferReflect, TransferPeak, FirstShift, FirstBounds, FirstMask, .... Last result: `eval_step`.
-/

/-! ### Correct -/
section
namespace Harborth.OddGrid.Slot
open MvPolynomial
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {S : System a b} {c : Poly a b}

def nilTail (a b : ℕ) : Tail a b where
  e := 0
  r := 0
  recurs := by simp
  finite := ⟨0,by simp⟩

def addHead (T : Tail a b) (p : Poly a b) : Tail a b where
  e i := if i = 0 then T.e i + p else T.e i
  r i := if i = 0 then T.r i + p else T.r i
  recurs i := by simp only [Nat.succ_ne_zero,if_false,T.recurs i]; split <;> ring
  finite := by
    obtain ⟨n,h⟩ := T.finite
    exact ⟨n+1,fun i hi => by rw [if_neg (by omega),h i (by omega)]⟩

def correct (S : System a b) (p : Poly a b) : System a b :=
  ⟨addHead S.A p,nilTail a b⟩

theorem central_prod (hc : c ∈ central a b) {E : Poly a b}
    (he : E ∈ span a b (fun _ _ s t => s < a ∧ t < b)) :
    M G (wz * c * E) = 0 := by
  rw [mul_assoc]
  apply pre_free
  exact span_mul hc he (by intros; omega)

theorem correct_lift (hs : Lift G S) (hc : c ∈ central a b) : Lift G (correct S c) := by
  constructor
  · intro i
    simp only [correct,addHead]
    split
    next hi =>
      subst i
      refine Submodule.add_mem _ (hs.dimA 0) (span_mono ?_ hc)
      unfold shapeA; intros; omega
    exact hs.dimA i
  · intro i; exact Submodule.zero_mem _
  · intro i E h
    simp only [correct,addHead]
    split
    next hi =>
      subst i
      rw [mul_add,add_mul,map_add,hs.vanA 0 E h,zero_add]
      apply central_prod hc
      exact span_mono (by unfold testA; intros; omega) h
    exact hs.vanA i E h
  · simp [correct,nilTail]
  · simp [correct,nilTail]
  · simp [correct,nilTail]

theorem correct_central (hs : Central G S) (hc : c ∈ central a b) : Central G (correct S c) := by
  constructor
  · intro i
    simp only [correct,addHead]
    split
    next hi =>
      subst i
      exact Submodule.add_mem _ (hs.dimA 0) hc
    exact hs.dimA i
  · simp [correct,nilTail]
  · intro i E h
    simp only [correct,addHead]
    split
    next hi =>
      subst i
      rw [mul_add,add_mul,map_add,hs.vanA 0 E h,zero_add]
      exact central_prod hc (span_mono (by intros; omega) h)
    exact hs.vanA i E h

theorem correct_J (S : System a b) (p : Poly a b) :
    (correct S p).J = S.A.r 0 + rev (S.A.r 0) + (p + rev p) := by
  simp [System.J,System.r,correct,addHead,nilTail,rev]
  exact add_add_add_comm _ _ _ _

theorem nilB (hs : Central G S) (i : ℕ) : S.B.r i = 0 := by
  induction i using tail_ind S.B with
  | z _ h => exact h
  | step i h => rw [S.B.recurs i,h,hs.dimB,mul_zero,add_zero]

end
end Harborth.OddGrid.Slot
end

/-! ### TransferGrade -/
section
namespace Harborth.OddGrid.Slot.Transfer
open MvPolynomial
noncomputable section
variable {a b : ℕ} {P Q : Pred} {f g : Poly a b}

variable {G : B1 a b 1} {S : System a b}
theorem A_mem (h : Lift G S ∨ Central G S) (j : ℕ) :
    S.A.e j ∈ span a b (shapeA a b j) := by
  rcases h with h|h
  · exact h.dimA j
  · exact span_mono (by unfold shapeA; intros; omega) (h.dimA j)

theorem B_mem (h : Lift G S ∨ Central G S) (j : ℕ) :
    S.B.e j ∈ span a b (shapeB a b j) := by
  rcases h with h|h
  · exact h.dimB j
  · rw [h.dimB]; exact Submodule.zero_mem _

theorem shift_mem {x y s t : ℕ} (hf : f ∈ span a b P)
    (h : ∀ i j k l, P i j k l → Q (x+i) (y+j) (s+k) (t+l)) :
    mono x y s t * f ∈ span a b Q := by
  apply span_map (LinearMap.mul (K a b) _ (mono x y s t)) hf
  intro i j k l p
  change mono x y s t * mono i j k l ∈ _
  rw [mono_mul]; exact mono_mem (h _ _ _ _ p)

def grade (a b n : ℕ) : Pred := fun x y s t =>
  x < a ∧ x+s+n < 2*a ∧ y+t+n ≤ 2*b ∧ x+t+n < a+b ∧ y+s+n < a+b ∧
  ∃ j, x+n+j ≤ a ∧ y+n+j ≤ b ∧ s ≤ a+j ∧ t ≤ b+j ∧ j < y+t ∧
    (x+n+j < a ∨ (0 < n+j ∧ t < b+j))

theorem d_mem (h : Lift G S ∨ Central G S) (n : ℕ) :
    d S n ∈ span a b (grade a b n) := by
  unfold d
  rw [show (X 1 : Poly a b) = mono 0 1 0 0 by simp [mono],
      show (X 3 : Poly a b) = mono 0 0 0 1 by simp [mono]]
  refine Submodule.add_mem _ (shift_mem (A_mem h n) ?_) (shift_mem (B_mem h n) ?_)
  · intro x y s t k
    unfold shapeA at k
    exact ⟨by omega,by omega,by omega,by omega,by omega,0,by omega⟩
  · intro x y s t k
    unfold shapeB at k
    exact ⟨by omega,by omega,by omega,by omega,by omega,0,by omega⟩

theorem W_mem (h : Lift G S ∨ Central G S) (n : ℕ) :
    W S n ∈ span a b (grade a b n) := by
  obtain ⟨N,hn⟩ := S.A.finite
  obtain ⟨M,hm⟩ := S.B.finite
  suffices ∀ j n, N+M ≤ n+j → W S n ∈ span a b (grade a b n) from this (N+M) n (by omega)
  intro j
  induction j with
  | zero =>
    intro n k
    simp [W,hn n (by omega),hm n (by omega)]
  | succ j ih =>
    intro n k
    rw [show W S n = d S n + v * W S (n+1) by
      unfold W d; rw [S.A.recurs n,S.B.recurs n]; ring,
      show (v : Poly a b) = mono 0 0 1 1 by simp [v,mono]]
    refine Submodule.add_mem _ (d_mem h n) (shift_mem (ih (n+1) (by omega)) ?_)
    rintro x y s t ⟨_,_,_,_,_,z,hz⟩
    exact ⟨by omega,by omega,by omega,by omega,by omega,z+1,by omega⟩

theorem J_mem (h : Lift G S ∨ Central G S) :
    S.J ∈ four a b (2*a) (2*b) (a+b) (a+b) := by
  have m (n : ℕ) : S.r n ∈ span a b (fun x y s t =>
      x+s+n < 2*a ∧ y+t+n < 2*b ∧ x+t+n < a+b ∧ y+s+n < a+b) := by
    induction n using backwards S with
    | z i hi => rw [hi]; exact Submodule.zero_mem _
    | step i ih =>
      rw [recurs S i,e,show (v : Poly a b) = mono 0 0 1 1 by simp [v,mono]]
      refine Submodule.add_mem _ (Submodule.add_mem _ (span_mono ?_ (A_mem h i))
        (span_mono ?_ (B_mem h i))) (shift_mem ih ?_)
      · unfold shapeA; intros; omega
      · unfold shapeB; intros; omega
      · intros; omega
  unfold System.J four
  exact Submodule.add_mem _ (m 0) (span_rev (m 0) (by intros; omega))

theorem xi_mem : (xi : Poly a b) ∈ span a b (fun x y s t => x+s=1 ∧ y+t=0) := by
  rw [show (xi : Poly a b) = mono 1 0 0 0 + mono 0 0 1 0 by simp [xi,mono]]
  exact Submodule.add_mem _ (mono_mem (by decide)) (mono_mem (by decide))

end
end Harborth.OddGrid.Slot.Transfer
end

/-! ### TransferDirect -/
section
namespace Harborth.OddGrid.Slot.Transfer
open MvPolynomial
noncomputable section
variable {a b : ℕ} {P Q : Pred} {f g : Poly a b}

open Finset
variable {G : B1 a b 1} {S : System a b} {i u w : ℕ}

theorem mirror {Z : Type} [CommRing Z] [CharP Z 2] (f : ℕ → Z) (i : ℕ)
    (h : ∀ j k, j+k+1 = 2*i → f j = f k) :
    ∑ j ∈ range (2*i), f j = 0 := by
  induction i generalizing f with
  | zero => simp
  | succ i ih =>
    rw [show 2*(i+1) = 2*i+1+1 by omega,sum_range_succ,sum_range_succ',
      ih (fun n => f (n+1)) (by intros; apply h; omega),
      zero_add,h 0 (2*i+1) (by omega),CharTwo.add_self_eq_zero]

theorem center {Z : Type} [CommRing Z] [CharP Z 2] (f : ℕ → Z) (i : ℕ)
    (h : ∀ j k, j+k = 2*i → f j = f k) :
    ∑ j ∈ range (2*i+1), f j = f i := by
  induction i generalizing f with
  | zero => simp
  | succ i ih =>
    rw [show 2*(i+1) = 2*i+1+1 by omega,sum_range_succ,sum_range_succ',
      ih (fun n => f (n+1)) (by intros; apply h; omega),
      add_assoc,h 0 (2*i+2) (by omega),CharTwo.add_self_eq_zero,add_zero]

def pair (S : System a b) (j k : ℕ) :=
  eta * S.A.r j * S.A.r k + X 3 * S.r j * S.r k

theorem pair_swap (S : System a b) (j k : ℕ) : pair S j k = pair S k j := by
  unfold pair; ring

theorem conv (S : System a b) (i : ℕ) :
    ∑ j ∈ range (2*i), (pair S (j+1) (2*i-(j+1)) + v * pair S (j+1) (2*i-j)) =
      pair S i i + pair S 0 (2*i) := by
  have h := center (fun k => pair S k (2*i-k)) i (by
    intro j k e; rw [show 2*i-j = k by omega,show 2*i-k = j by omega,pair_swap])
  rw [sum_range_succ',Nat.sub_zero,show 2*i-i=i by omega] at h
  rw [sum_add_distrib,mirror (fun j => v * pair S (j+1) (2*i-j)) i (by
    intro j k e; rw [show 2*i-j=k+1 by omega,show 2*i-k=j+1 by omega,pair_swap]),add_zero]
  rw [← h,add_assoc,CharTwo.add_self_eq_zero,add_zero]

theorem mixed_zero (H : Lift G S ∨ Central G S) (hu : u < i) (hw : w < i)
    {j k : ℕ} (hj : 0 < j) (hk : j+k=2*i) :
    M G (wz * L u w * S.B.r j * S.A.e k) = 0 := by
  rcases H with h|h
  · rw [show wz * L u w * S.B.r j * S.A.e k =
        wz * S.B.r j * (L u w * S.A.e k) by ac_rfl]
    apply h.vanB
    apply shift_mem (h.dimA k)
    unfold testB shapeA; intros; omega
  · simp [zero_tail S.B h.dimB]

theorem direct_term (H : Lift G S ∨ Central G S) (hu : u < i) (hw : w < i)
    {j k : ℕ} (hj : 0 < j) (hk : j+k=2*i) :
    F G S j (L u w * d S k) =
      M G (xi * L u w * (pair S j k + v * pair S j (k+1))) := by
  have e := mixed_zero H hu hw hj hk
  unfold F
  rw [← add_zero (M G _),← e,← map_add]
  congr 1
  unfold pair d System.r
  rw [S.A.recurs k,S.B.recurs k]
  unfold xi eta wz
  ring_nf
  simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero, show (4 : Poly a b) = 0 by rw [show (4 : Poly a b) = 2+2 by ring,CharTwo.add_self_eq_zero]]

theorem pair_self (S : System a b) (i : ℕ) :
    pair S i i = X 1 * (S.A.r i)^2 + X 3 * (S.B.r i)^2 := by
  unfold pair System.r eta
  ring_nf
  simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]

theorem pair_end (H : Lift G S ∨ Central G S) (hu : u < i) (hw : w < i) :
    M G (xi * L u w * pair S 0 (2*i)) = F G S 0 (L u w * W S (2*i)) := by
  have e : M G (wz * L u w * S.A.r (2*i) * S.B.r 0) = 0 := by
    rcases H with h|h
    · exact h.mixA _ _ _ (by omega) (by omega)
    · simp [zero_tail S.B h.dimB]
  unfold F
  rw [← add_zero (M G _),← e,← map_add]
  congr 1
  unfold pair System.r W xi eta wz
  ring_nf
  simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]

theorem direct : DirectGoal := by
  intro a b ha hb G S p h i u w hi hu hw hw'
  have k : ∑ j ∈ range (2*i), F G S (j+1) (L u w * d S (2*i-(j+1))) =
      M G (xi * L u w * (pair S i i + pair S 0 (2*i))) := by
    rw [← conv,mul_sum,map_sum]
    refine sum_congr rfl fun j hj => ?_
    have l := mem_range.mp hj
    rw [direct_term p.kind hu hw' (by omega) (by omega),
      show 2*i-(j+1)+1=2*i-j by omega]
  rw [k,mul_add,map_add,pair_end p.kind hu hw',pair_self,
    ← add_assoc]
  unfold sq
  rw [CharTwo.add_self_eq_zero,zero_add]

end
end Harborth.OddGrid.Slot.Transfer
end

/-! ### TransferMask -/
section
namespace Harborth.OddGrid.Slot.Transfer
open MvPolynomial
noncomputable section
variable {a b : ℕ} {P Q : Pred} {f g : Poly a b}

variable {G : B1 a b 1} {S : System a b} {i u w : ℕ}

theorem mask_support (h : Lift G S ∨ Central G S) (hu : u < i) (hw : w < i) :
    S.J * (xi * (L u w * W S (2*i))) ∈ four a b (4*a) (4*b) (2*a+2*b) (2*a+2*b) := by
  have k : L u w * W S (2*i) ∈ span a b (fun x y s t =>
      x+s+2 < 2*a ∧ y+t+2 ≤ 2*b ∧ x+t+2 < a+b ∧ y+s+2 < a+b) := by
    apply shift_mem (W_mem h _)
    unfold grade; intros; omega
  have r : xi * (L u w * W S (2*i)) ∈ four a b (2*a) (2*b) (a+b) (a+b) :=
    span_mul xi_mem k (by intros; omega)
  exact span_mul (J_mem h) r (by intros; omega)

theorem mask_free (h : Lift G S ∨ Central G S) (hu : u < i) (hw : w < i) :
    M G (xi * rev (S.r 0) * (rev (L u w) * rev (W S (2*i)))) = 0 := by
  have r : rev (S.r 0) ∈ span a b (fun _ _ s t => s < a ∧ t < b) :=
    span_rev (r_mem h 0) (by unfold shape; intros; omega)
  have k : rev (L u w) * rev (W S (2*i)) ∈ span a b (fun _ _ s t =>
      s+2 ≤ a ∧ t+2 ≤ b) := by
    rw [show rev (L u w) * rev (W S (2*i)) = rev (L u w * W S (2*i)) by
      unfold rev; rw [map_mul]]
    have l : L u w * W S (2*i) ∈ span a b (fun x y _ _ => x+2 ≤ a ∧ y+2 ≤ b) := by
      apply shift_mem (W_mem h _)
      rintro x y s t ⟨_,_,_,_,_,j,p⟩; omega
    exact span_rev l (by intros; omega)
  have m : xi * rev (S.r 0) ∈ span a b (fun _ _ s t => s ≤ a ∧ t < b) :=
    span_mul xi_mem r (by intros; omega)
  exact free_target G (span_mul m k (by intros; omega))

theorem reflect_like (h : Lift G S ∨ Central G S) (hu : u < i) (hw : w < i) :
    M G (xi * rev (S.r 0) * (L u w * W S (2*i))) =
      F G S (2*i) (L u w * rev (W S 0)) := by
  have k : M G (wz * L u w * S.A.r (2*i) * rev (S.A.r 0)) = 0 ∧
      M G (wz * L u w * S.B.r (2*i) * rev (S.B.r 0)) = 0 := by
    rcases h with h|h
    · exact ⟨likeA h h (by omega) (by omega),likeB h h (by omega) (by omega)⟩
    exact ⟨likeC h h (by omega) (by omega),by simp [zero_tail S.B h.dimB]⟩
  apply CharTwo.add_eq_zero.mp
  unfold F
  rw [← map_add]
  have r := congrArg₂ (· + ·) k.1 k.2
  rw [← map_add,add_zero] at r
  convert r using 2
  have x : rev (X 1 : Poly a b) = X 3 := by simp [rev,flip]
  have y : rev (X 3 : Poly a b) = X 1 := by simp [rev,flip]
  simp only [W,System.r,rev,map_add,map_mul,show rename flip (X 1 : Poly a b) = X 3 from x,
    show rename flip (X 3 : Poly a b) = X 1 from y,wz,xi]
  ring_nf
  simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]

theorem mask : MaskGoal := by
  intro a b ha hb G S p h i u w hi hu hw hw'
  have dξ : xi ∣ S.J * (xi * (L u w * W S (2*i))) := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have e := mask_rule G (mask_support p.kind hu hw') dξ
  rw [R_col G (ordered_mul G p.vanish _) dξ,col_zero G (dvd_mul_of_dvd_left h.1 _)] at e
  have r : rev (S.J * (xi * (L u w * W S (2*i)))) =
      S.J * (xi * (rev (L u w) * rev (W S (2*i)))) := by
    have j : rev S.J = S.J := rev_twice _
    have x : rev (xi : Poly a b) = xi := by simp [rev,flip,xi,add_comm]
    unfold rev at *
    rw [map_mul,j,map_mul,x,map_mul]
  rw [r,System.J,add_mul,add_mul (S.r 0),map_add,map_add (M G) (_ * (_ * (_ * _))) (_ * _)] at e
  simp only [← mul_assoc,mul_comm _ (xi : Poly a b)] at e
  simp only [mul_assoc] at e
  have r₁ := reflect_like p.kind hu hw'
  have r₂ := mask_free p.kind hu hw'
  simp only [mul_assoc] at r₁ r₂
  rw [r₁,r₂,add_zero] at e
  apply CharTwo.add_eq_zero.mp
  unfold F at *
  simpa only [add_assoc,mul_assoc] using e.symm

end
end Harborth.OddGrid.Slot.Transfer
end

/-! ### TransferCap -/
section
namespace Harborth.OddGrid.Slot.Transfer
open MvPolynomial
noncomputable section
variable {a b : ℕ} {P Q : Pred} {f g : Poly a b}

open Index
variable {G : B1 a b 1} {S : System a b} {i u w : ℕ}

def cap (a b l n : ℕ) : Index :=
  ⟨l,a+l-2,n-b,a-1,min n b⟩

theorem cap_value (hb : 2 ≤ b) (H : Lift G S ∨ Central G S)
    {p : Index} (hp : p.ok a b) (hd : p.D a = 1) :
    phi G S p = phi G S (cap a b (p.i+(a-1-p.s)) (p.n+(a-1-p.s))) := by
  suffices ∀ j (p : Index), p.ok a b → p.D a = 1 → a-1-p.s = j →
      phi G S p = phi G S (cap a b (p.i+j) (p.n+j)) from this _ p hp hd rfl
  intro j
  induction j with
  | zero =>
    rintro ⟨l,x,y,s,t⟩ h d e
    simp only [Index.ok,box] at h
    simp only [Index.D] at d
    simp only [cap,Index.n,Nat.add_zero] at *
    rw [show a+l-2=x by omega,show a-1=s by omega]
    exact relocate H h (by omega) (by omega) (by omega)
  | succ j ih =>
    intro p k d e
    obtain ⟨l,x,y,s,t⟩ := p
    simp only [Index.ok,box] at k
    simp only [Index.D] at d
    simp only at e
    let z := min t (b-1)
    let r := y+t-z
    have m : box a b l x r s z := by unfold box r z; omega
    have eq := (relocate H k m.2.2.2.1 m.2.2.2.2.1 (by unfold r z; omega)).trans
      (advance H m (by omega) (by unfold z; omega))
    rw [eq,ih ⟨l+1,x,r,s+1,z+1⟩ (by simp only [Index.ok,box,r,z]; omega)
      (by simp only [Index.D]; omega) (by simp only; omega)]
    simp only [Index.n]
    congr 2 <;> (try unfold r z) <;> omega

theorem free_step (H : Lift G S ∨ Central G S) (l x y s t : ℕ)
    (hs : s+1<a) (ht : t<b) :
    phi G S ⟨l,x,y,s,t⟩ = phi G S ⟨l+1,x,y,s+1,t+1⟩ := by
  have m : xi * e S l ∈ span a b (fun _ _ s t => s ≤ a+1 ∧ t ≤ b) :=
    span_mul xi_mem (e_mem H l) (by intros; omega)
  have k : xi * e S l * mono x y s t ∈ span a b (fun _ _ s t => s < 2*a ∧ t < 2*b) :=
    span_mul m (mono_mem (P:=fun _ _ r w => r+1 < a ∧ w < b) ⟨hs,ht⟩) (by intros; omega)
  simp only [phi]
  rw [recurs S l,mul_add,add_mul,map_add,free_target G k,zero_add]
  congr 1
  simp only [mono,v,pow_succ]; ring

theorem many_steps (H : Lift G S ∨ Central G S) {l x y s t j : ℕ}
    (hs : s+j<a) (ht : t+j≤b) :
    phi G S ⟨l,x,y,s,t⟩ = phi G S ⟨l+j,x,y,s+j,t+j⟩ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    exact (ih (by omega) (by omega)).trans
      (free_step H _ _ _ _ _ (by omega) (by omega))

def collapse (a b l x y s t : ℕ) := cap a b (l+(a-1-s)) (y+t+(a-1-s))

theorem collapse_value (hb : 2 ≤ b) (H : Lift G S ∨ Central G S)
    (kill : ∀ q, high a b i u w q → phi G S q = 0)
    {l x y s t j : ℕ} (hs : s+j<a) (ht : t+j≤b)
    (k : box a b (l+j) x y (s+j) (t+j))
    (d : x+s+2*i+1 ≤ 2*a+l+2*u)
    (hn : 2*w ≤ y+t+j)
    (hn' : w+1=i → l ≤ y+t ∨ (l=y+t+1 ∧ 2*i ≤ l+j+1)) :
    phi G S ⟨l,x,y,s,t⟩ =
      if x+s+3 = 2*a+l then phi G S (collapse a b l x y s t) else 0 := by
  rw [many_steps H hs ht]
  split
  · rw [cap_value (p:=⟨l+j,x,y,s+j,t+j⟩) hb H k (by simp only [Index.D]; omega)]
    simp only [collapse,Index.n]
    congr 2 <;> omega
  · apply kill
    refine ⟨k,?_,?_,?_,?_⟩
    · simp only [Index.D]; unfold box at k; omega
    · simp only [Index.D]; omega
    · simp only [Index.n]; omega
    · intro he
      specialize hn' he
      simp only [Index.n]; omega

end
end Harborth.OddGrid.Slot.Transfer
end

/-! ### TransferShadow -/
section
namespace Harborth.OddGrid.Slot.Transfer
open MvPolynomial
noncomputable section
variable {a b : ℕ} {P Q : Pred} {f g : Poly a b}

open Index
variable {G : B1 a b 1} {S : System a b} {i u w : ℕ}

def mark (T : ℕ → ℕ → ℕ → K a b) : Poly a b →ₗ[K a b] K a b :=
  (basisMonomials (Fin 4) (K a b)).constr (K a b) fun m => T (m 0) (m 2) (m 1+m 3)

theorem mark_mono (T : ℕ → ℕ → ℕ → K a b) (x y s t : ℕ) :
    mark T (mono x y s t) = T x s (y+t) := by
  rw [mono_eq]
  have h : (monomial (expo x y s t) 1 : Poly a b) =
      (basisMonomials (Fin 4) (K a b)) (expo x y s t) := by rfl
  rw [h,mark,Module.Basis.constr_basis]
  simp [expo]

theorem mark_py (T : ℕ → ℕ → ℕ → K a b) (f : Poly a b) :
    mark T (py 0 f) = mark T f := by
  induction f using by_mono with
  | h => simp [py,onMono_apply,mark_mono]
  | z => simp
  | add _ _ i j => simp only [map_add,i,j]
  | scale _ _ i => simp only [map_smul,i]

theorem py_W (S : System a b) (n : ℕ) : py 0 (W S n) = py 0 (X 1 * S.r n) := by
  have z := py_eta 0 (S.B.r n)
  rw [eta,add_mul,map_add,CharTwo.add_eq_zero] at z
  rw [W,System.r,mul_add,map_add,map_add,z]

theorem mark_W (T : ℕ → ℕ → ℕ → K a b) (S : System a b) (n : ℕ) :
    mark T (W S n) = mark (fun x s k => T x s (k+1)) (py 0 (S.r n)) := by
  rw [← mark_py T,py_W,mark_py,mark_py]
  generalize S.r n = f
  induction f using by_mono with
  | h x y s t =>
    rw [show (X 1 : Poly a b) = mono 0 1 0 0 by simp [mono],mono_mul,mark_mono,mark_mono]
    simp [add_assoc,add_comm,add_left_comm]
  | z => simp
  | add _ _ i j => rw [mul_add,map_add,i,j,map_add]
  | scale _ _ i => rw [mul_smul_comm,map_smul,i,map_smul]

theorem py_mem (H : Lift G S ∨ Central G S) (h : eta ∣ S.J) (ha : 2 ≤ a) (l : ℕ) :
    py 0 (S.r l) ∈ span a b (fun x y s t =>
      x+l ≤ a ∧ x < a ∧ s < a ∧ y+t+l < 2*b ∧ t=0) := by
  have m : py 0 (S.r l) ∈ span a b (fun x y _ t =>
      x+l ≤ a ∧ x < a ∧ y+t+l < 2*b ∧ t=0) := by
    apply span_map _ (r_mem H _)
    intro x y s t p
    rw [py,onMono_apply]
    apply mono_mem; unfold shape at p; omega
  have k : py 0 (S.r l) ∈ span a b (fun _ _ s _ => s ≤ a-1) :=
    span_iff.mpr (degreeOf_le_iff.mp (deg_py H h l))
  exact span_mono (by intros; omega) (span_both m k)

def shadow (G : B1 a b 1) (S : System a b) (l c d e f : ℕ) (x s n : ℕ) : K a b :=
  if s+c+x+e+3 = 2*a+l then phi G S (cap a b (l+(a-1-(x+e))) (n+d+f+(a-1-(x+e))))
  else 0

theorem reflect_mark (l c d e f : ℕ) (T : ℕ → ℕ → ℕ → K a b)
    (h : ∀ x y s t, P x y s t → phi G S ⟨l,s+c,t+d,x+e,y+f⟩ = T x s (y+t))
    {p : Poly a b} (hp : p ∈ span a b P) :
    F G S l (mono c d e f * rev p) = mark T p := by
  unfold F rev
  induction hp using Submodule.span_induction with
  | mem p m =>
    obtain ⟨x,y,s,t,k,rfl⟩ := m
    rw [← rev,rev_mono,mono_mul,mark_mono,add_comm c,add_comm d,add_comm e,add_comm f]
    exact h x y s t k
  | zero => simp
  | add _ _ _ _ i j => simp only [map_add,mul_add,i,j]
  | smul _ _ _ i => simp only [map_smul,mul_smul_comm,i]

end
end Harborth.OddGrid.Slot.Transfer
end

/-! ### TransferReflect -/
section
namespace Harborth.OddGrid.Slot.Transfer
open MvPolynomial
noncomputable section
variable {a b : ℕ} {P Q : Pred} {f g : Poly a b}

open Index
variable {G : B1 a b 1} {S : System a b} {i u w : ℕ}

theorem shadow_at (hb : 2 ≤ b) (H : Lift G S ∨ Central G S)
    (kill : ∀ q, high a b i u w q → phi G S q = 0)
    {l c d e f x y s t j : ℕ} (hs : x+e+j<a) (ht : y+f+j≤b)
    (k : box a b (l+j) (s+c) (t+d) (x+e+j) (y+f+j))
    (hd : s+c+x+e+2*i+1 ≤ 2*a+l+2*u)
    (hn : 2*w ≤ t+d+y+f+j)
    (hn' : w+1=i → l ≤ t+d+y+f ∨ (l=t+d+y+f+1 ∧ 2*i ≤ l+j+1)) :
    phi G S ⟨l,s+c,t+d,x+e,y+f⟩ = shadow G S l c d e f x s (y+t) := by
  rw [collapse_value hb H kill hs ht k (by omega) (by omega) (by intros; specialize hn' ‹_›; omega)]
  unfold shadow collapse
  rw [← add_assoc (s+c) x e,show t+d+(y+f)=y+t+d+f by omega]

theorem left_box {a b i u w x y s t : ℕ}
    (hi : 2 ≤ i) (hu : u < i) (hw : w < i)
    (k : grade a b 0 x y s t) :
    ∃ j, x+j < a ∧ y+j ≤ b ∧ box a b (2*i+j) (s+2*u) (t+2*w) (x+j) (y+j) := by
  obtain ⟨_,_,_,_,_,j,hj⟩ := k
  by_cases lt : x+j < a
  · exact ⟨j,lt,by omega,by unfold box; omega⟩
  · exact ⟨j-1,by omega,by omega,by unfold box; omega⟩

theorem left_shadow (hb : 2 ≤ b) (H : Lift G S ∨ Central G S)
    (hi : 2 ≤ i) (hu : u < i) (hw : w < i)
    (kill : ∀ q, high a b i u w q → phi G S q = 0) :
    F G S (2*i) (L u w * rev (W S 0)) =
      mark (shadow G S (2*i) (2*u) (2*w) 0 0) (W S 0) := by
  refine reflect_mark _ _ _ _ _ _ ?_ (W_mem H 0)
  intro x y s t k
  obtain ⟨j,hs,ht,q⟩ := left_box hi hu hw k
  obtain ⟨_,_,_,_,_,z,hz⟩ := k
  exact shadow_at (j:=j) hb H kill hs ht q (by omega) (by omega) (by intros; omega)

theorem right_shadow (hb : 2 ≤ b) (H : Lift G S ∨ Central G S)
    (hi : 2 ≤ i) (hu : u < i) (hw : w < i)
    (kill : ∀ q, high a b i u w q → phi G S q = 0) :
    F G S 0 (rev (L u w) * rev (W S (2*i))) =
      mark (shadow G S 0 0 0 (2*u) (2*w)) (W S (2*i)) := by
  rw [L,rev_mono]
  refine reflect_mark _ _ _ _ _ _ ?_ (W_mem H _)
  rintro x y s t ⟨_,_,_,_,_,j,hj⟩
  apply shadow_at (j:=j+1) hb H kill
  · omega
  · omega
  · unfold box; omega
  · omega
  · omega
  · intros; omega

theorem left_zero (ha : 2 ≤ a) (hb : 2 ≤ b) (H : Lift G S ∨ Central G S)
    (hd : eta ∣ S.J) (hi : 2 ≤ i) (hu : u < i) (hw : w < i)
    (kill : ∀ q, high a b i u w q → phi G S q = 0) :
    F G S (2*i) (L u w * rev (W S 0)) = 0 := by
  rw [left_shadow hb H hi hu hw kill,mark_W]
  apply LinearMap.mem_ker.mp
  refine Submodule.span_le.mpr ?_ (py_mem H hd ha 0)
  rintro _ ⟨x,y,s,t,k,rfl⟩
  apply LinearMap.mem_ker.mpr
  rw [mark_mono,shadow,if_neg (by omega)]

end
end Harborth.OddGrid.Slot.Transfer
end

/-! ### TransferPeak -/
section
namespace Harborth.OddGrid.Slot.Transfer
open MvPolynomial
noncomputable section
variable {a b : ℕ} {P Q : Pred} {f g : Poly a b}

open Index
variable {G : B1 a b 1} {S : System a b} {i u w : ℕ}

theorem cap_zero_one (ha : 2 ≤ a) (hb : 2 ≤ b) (H : Lift G S ∨ Central G S)
    (hd : First.DoneX G S) {n : ℕ} (hn : 1 ≤ n) (hn' : n+2 ≤ 2*b) :
    phi G S (cap a b 1 (n+1)) = phi G S (cap a b 0 n) := by
  let y := n-b
  let t := min n b
  let p : Index := ⟨0,a-1,y,a-2,t⟩
  have k : p.ok a b := by simp only [Index.ok,box,p,y,t]; omega
  have z := cap_value hb H k (by simp only [Index.D,p]; omega)
  rw [show p.i+(a-1-p.s)=1 by unfold p; simp only; omega,
    show p.n+(a-1-p.s)=n+1 by simp only [p,Index.n,y,t]; omega] at z
  rw [← z]
  have eq := hd.2 0 a le_rfl (a-2) (by omega) t (by unfold t; omega) y (by unfold y; omega)
  rw [First.shift_zero,First.shift_zero,← System.r] at eq
  apply CharTwo.add_eq_zero.mp
  simp only [phi,p,cap,Nat.add_zero]
  rw [← map_add]
  convert eq using 2
  change xi * S.r 0 * mono (a-1) y (a-2) t + xi * S.r 0 * mono (a-2) y (a-1) t =
    (mono a y (a-2) t + mono (a-2) y a t) * S.r 0
  rw [show a-1=a-2+1 by omega]
  conv_rhs =>
    enter [1,1]
    rw [show (mono a y (a-2) t : Poly a b) = mono (a-2+1+1) y (a-2) t by
      congr 1; omega]
  conv_rhs =>
    enter [1,2]
    rw [show (mono (a-2) y a t : Poly a b) = mono (a-2) y (a-2+1+1) t by
      congr 1; omega]
  simp only [mono,xi,pow_succ]
  ring_nf
  simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]

def peakMark (G : B1 a b 1) (S : System a b) (i u w x s n : ℕ) : K a b :=
  if u+1=i ∧ x+2*i=a ∧ s+1=a then phi G S (cap a b 0 (n+2*w+1)) else 0

theorem peak_mark (G : B1 a b 1) (S : System a b) (i u w : ℕ) (f : Poly a b) :
    peak G S i u w f = mark (peakMark G S i u w) f := by
  unfold peak F
  induction f using by_mono with
  | h x y s t =>
    rw [onMono_apply,mark_mono,peakMark]
    split
    · rfl
    · simp
  | z => simp
  | add _ _ i j => simp only [map_add,mul_add,i,j]
  | scale _ _ i => simp only [map_smul,mul_smul_comm,i]

theorem reflected : ReflectedGoal := by
  intro a b ha hb G S p h i u w hi hu hw hw' kill
  rw [left_zero ha hb p.kind h.1 hi hu hw' kill,zero_add,
    right_shadow hb p.kind hi hu hw' kill,mark_W,peak_mark,← mark_py (peakMark G S i u w)]
  have m := py_mem p.kind h.1 ha (2*i)
  generalize py 0 (S.r (2*i)) = f at m ⊢
  induction m using Submodule.span_induction with
  | mem f k =>
    obtain ⟨x,y,s,t,r,rfl⟩ := k
    rw [mark_mono,mark_mono,shadow,peakMark]
    split
    · rw [if_pos (by omega)]
      rw [show 0+(a-1-(x+2*u)) = 1 by omega,
        show y+t+1+0+2*w+(a-1-(x+2*u)) = y+t+2*w+1+1 by omega]
      exact cap_zero_one ha hb p.kind h (by omega) (by omega)
    · rw [if_neg (by omega)]
  | zero => simp
  | add _ _ _ _ k l => rw [map_add,map_add,k,l]
  | smul _ _ _ k => rw [map_smul,map_smul,k]

end
end Harborth.OddGrid.Slot.Transfer
end

/-! ### FirstShift -/
section
namespace Harborth.OddGrid.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b j : ℕ} {G : B1 a b 1} {S : System a b}
variable {T : Tail a b}

def stop (T : Tail a b) : Prop := T.r (a+b+1) = 0

theorem stopped {P : ℕ → Pred} (h : ∀ i, T.e i ∈ span a b (P i))
    (k : ∀ i x y s t, P i x y s t → i ≤ a+b) : stop T := by
  obtain ⟨n,m⟩ := T.finite
  suffices ∀ d i, n ≤ i+d → a+b < i → T.r i = 0 from this n _ (by omega) (by omega)
  intro d
  induction d with
  | zero => intro i hi _; exact m i hi
  | succ d ih =>
    intro i hi l
    rw [T.recurs i,ih (i+1) (by omega) (by omega),mul_zero,add_zero]
    by_contra z
    obtain ⟨u,m⟩ := support_nonempty.mpr z
    exact l.not_ge (k i _ _ _ _ (span_iff.mp (h i) u m))

theorem stopA (H : Lift G S ∨ Central G S) : stop S.A :=
  stopped (A_mem H) (by unfold shapeA; intros; omega)

theorem stopB (H : Lift G S ∨ Central G S) : stop S.B :=
  stopped (B_mem H) (by unfold shapeB; intros; omega)

def coeffs (T : Tail a b) (j : ℕ) : Poly a b :=
  ∑ l ∈ Ico j (a+b+1), l.choose j • (mono (l-j) l 0 0 * T.e l)

def next (T : Tail a b) (j : ℕ) : Poly a b :=
  ∑ l ∈ Ico j (a+b+1), l.choose j • (mono (l-j) l 0 0 * T.r (l+1))

def theta : Poly a b := X 0 * X 1 + v

theorem shift_next (h : stop T) (j : ℕ) : shift T (j+1) = X 1 * next T j := by
  rw [shift,if_neg (by omega),next,← sum_Ico_add' _ j (a+b) 1]
  by_cases k : j ≤ a+b
  · rw [sum_Ico_succ_top k]
    unfold stop at h
    rw [h,mul_zero,nsmul_zero,add_zero,mul_sum]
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

theorem step (h : stop T) (j : ℕ) : shift T j = coeffs T j + theta * next T j := by
  have eq : coeffs T j + v * next T j =
      ∑ l ∈ Ico j (a+b+1), l.choose j • (mono (l-j) l 0 0 * T.r l) := by
    rw [coeffs,next,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro l _
    rw [T.recurs l,mul_add,nsmul_add,mul_smul_comm,mul_left_comm v]
  rw [theta,add_mul,add_comm (X 0 * X 1 * _),← add_assoc,eq,pascal,shift_next h,
    mul_assoc,add_assoc,CharTwo.add_self_eq_zero,add_zero]

end
end Harborth.OddGrid.Slot.First
end

/-! ### FirstBounds -/
section
namespace Harborth.OddGrid.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b j : ℕ} {G : B1 a b 1} {S : System a b}

def totalX (S : System a b) (j : ℕ) := shift S.A j + shift S.B j
def totalC (S : System a b) (j : ℕ) := coeffs S.A j + coeffs S.B j
def totalY (S : System a b) (j : ℕ) := X 1 * shift S.A j + X 3 * shift S.B j
def totalD (S : System a b) (j : ℕ) := X 1 * coeffs S.A j + X 3 * coeffs S.B j

def faceA (a b j : ℕ) : Pred := fun x y s t =>
  x+j ≤ a ∧ y < b ∧ s < a ∧ t ≤ b ∧ (x+j < a ∨ (s+1=a ∧ t<b))
def faceB (a b j : ℕ) : Pred := fun x y s t =>
  y ≤ b ∧ x+j < a ∧ t < b ∧ s ≤ a ∧ (y < b ∨ (t+1=b ∧ s<a))

theorem nmem {P : Pred} {f : Poly a b} (n : ℕ) (h : f ∈ span a b P) :
    n • f ∈ span a b P := by
  induction n with
  | zero => rw [zero_nsmul]; exact Submodule.zero_mem _
  | succ n ih => rw [succ_nsmul]; exact Submodule.add_mem _ ih h

theorem coeffA_mem (H : Lift G S ∨ Central G S) (j : ℕ) :
    coeffs S.A j ∈ span a b (faceA a b j) := by
  apply Submodule.sum_mem
  intro l h
  have := (mem_Ico.mp h).1
  apply nmem
  apply shift_mem (A_mem H l)
  unfold faceA shapeA; intros; omega

theorem coeffB_mem (H : Lift G S ∨ Central G S) (j : ℕ) :
    coeffs S.B j ∈ span a b (faceB a b j) := by
  apply Submodule.sum_mem
  intro l h
  have := (mem_Ico.mp h).1
  apply nmem
  apply shift_mem (B_mem H l)
  unfold faceB shapeB; intros; omega

theorem Y_mem (H : Lift G S ∨ Central G S) {j : ℕ} (hj : 0 < j) :
    totalY S j ∈ span a b (fun x y s t => x+s+j < 2*a ∧ y+t ≤ 2*b ∧ x+t+j < a+b ∧
      y+s < a+b ∧ x+j ≤ a ∧ y ≤ b) := by
  have e : totalY S j = ∑ l ∈ Ico j (a+b+1),
      (l-1).choose (j-1) • (mono (l-j) l 0 0 * W S l) := by
    simp only [totalY,shift,if_neg hj.ne',mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    rw [mul_smul_comm,mul_smul_comm,← nsmul_add]
    unfold W
    congr 1
    ring
  rw [e]
  apply Submodule.sum_mem
  intro l h
  have := (mem_Ico.mp h).1
  apply nmem
  apply shift_mem (W_mem H l)
  rintro x y s t ⟨_,_,_,_,_,d,m⟩; omega

theorem D_mem (H : Lift G S ∨ Central G S) (j : ℕ) :
    totalD S j ∈ span a b (fun x y s t => x+j ≤ a ∧ s ≤ a ∧ y ≤ b ∧ t ≤ b ∧
       (y < b ∨ t < b ∨ (x+j < a ∧ s < a))) := by
  unfold totalD
  rw [show (X 1 : Poly a b) = mono 0 1 0 0 by simp [mono],
      show (X 3 : Poly a b) = mono 0 0 0 1 by simp [mono]]
  refine Submodule.add_mem _ (shift_mem (coeffA_mem H j) ?_) (shift_mem (coeffB_mem H j) ?_)
  · unfold faceA; intros; omega
  · unfold faceB; intros; omega

end
end Harborth.OddGrid.Slot.First
end

/-! ### FirstMask -/
section
namespace Harborth.OddGrid.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b n : ℕ} {G : B1 a b 1} {S : System a b}

def test (G : B1 a b 1) (S : System a b) (j : ℕ) (f : Poly a b) :=
  M G (xi * totalX S j * f)

theorem shift_test {T : Tail a b} {f : Poly a b} (hn : 0 < n)
    (z : ∀ l ≥ n, M G (wz * mono (l-n) l 0 0 * T.r l * f) = 0) :
    M G (wz * shift T n * f) = 0 := by
  simp only [shift,if_neg hn.ne',mul_sum,sum_mul,map_sum,mul_smul_comm,smul_mul_assoc,map_nsmul]
  refine sum_eq_zero fun l h => ?_
  rw [← mul_assoc,z l (mem_Ico.mp h).1,nsmul_zero]

theorem reflect (H : Lift G S ∨ Central G S) (hn : 0 < n) :
    M G (xi * rev (S.r 0) * totalY S n) = test G S n (rev (totalY S 0)) := by
  have k : M G (wz * shift S.A n * rev (S.A.r 0)) = 0 ∧
      M G (wz * shift S.B n * rev (S.B.r 0)) = 0 := by
    constructor
    · apply shift_test hn
      intro l hl
      rcases H with h|h
      · exact likeA h h (by omega) le_rfl
      exact likeC h h (by omega) le_rfl
    · apply shift_test hn
      intro l hl
      rcases H with h|h
      · exact likeB h h (by omega) le_rfl
      simp [zero_tail S.B h.dimB]
  apply CharTwo.add_eq_zero.mp
  unfold test
  rw [← map_add]
  have r := congrArg₂ (· + ·) k.1 k.2
  rw [← map_add,add_zero] at r
  apply Eq.trans _ r
  congr 1
  simp only [totalY,totalX,System.r,shift_zero,rev,map_add,map_mul,rename_X,
    show flip 1=3 from rfl,show flip 3=1 from rfl,wz,xi]
  ring_nf
  simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]

theorem mask (P : Prepared G S) (hn : 0 < n) :
    fold (col G) (S.J * (xi * totalY S n)) =
    test G S 0 (totalY S n) + test G S n (rev (totalY S 0)) + test G S 0 (rev (totalY S n)) := by
  have k := Y_mem P.kind hn
  have z : M G (xi * rev (S.r 0) * rev (totalY S n)) = 0 := by
    have r : rev (S.r 0) ∈ span a b (fun _ _ s t => s < a ∧ t < b) :=
      span_rev (r_mem P.kind 0) (by unfold shape; intros; omega)
    have t : rev (totalY S n) ∈ span a b (fun _ _ s t => s+n ≤ a ∧ t ≤ b) :=
      span_rev k (by intros; omega)
    have m : xi * rev (S.r 0) ∈ span a b (fun _ _ s t => s ≤ a ∧ t < b) :=
      span_mul xi_mem r (by intros; omega)
    exact free_target G (span_mul m t (by intros; omega))
  have m : xi * totalY S n ∈ span a b (fun x y s t =>
      x+s < 2*a ∧ y+t ≤ 2*b ∧ x+t < a+b ∧ y+s ≤ a+b) :=
    span_mul xi_mem k (by intros; omega)
  have dξ : xi ∣ S.J * (xi * totalY S n) := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have e := mask_rule G (span_mul (J_mem P.kind) m (by intros; omega)) dξ
  rw [R_col G (ordered_mul G P.vanish _) dξ] at e
  have r : rev (S.J * (xi * totalY S n)) = S.J * (xi * rev (totalY S n)) := by
    have j : rev S.J = S.J := rev_twice _
    have x : rev (xi : Poly a b) = xi := by simp [rev,flip,xi,add_comm]
    unfold rev at *
    rw [map_mul,j,map_mul,x]
  have eq (u : Poly a b) : M G (S.J * (xi * u)) =
      test G S 0 u + M G (xi * rev (S.r 0) * u) := by
    rw [System.J,add_mul,map_add,test,totalX,shift_zero,shift_zero,← System.r]
    congr 2 <;> ring
  rw [e,r,eq,eq,reflect P.kind hn,z,add_zero]

end
end Harborth.OddGrid.Slot.First
end

/-! ### FirstDirect -/
section
namespace Harborth.OddGrid.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b n j : ℕ} {G : B1 a b 1} {S : System a b}

def bil (S : System a b) (j k : ℕ) :=
  eta * shift S.A j * shift S.A k + X 3 * totalX S j * totalX S k

def corr (S : System a b) (j k : ℕ) :=
  theta * X 1 * (eta * next S.A j * next S.A k +
    X 3 * (next S.A j + next S.B j) * (next S.A k + next S.B k))

theorem direct_term (H : Lift G S ∨ Central G S) (r i : ℕ) :
    test G S (r+1) (totalD S i) =
      M G (xi * (bil S (r+1) i + corr S r i)) := by
  have z : M G (wz * shift S.B (r+1) * coeffs S.A i) = 0 := by
    apply shift_test (by omega)
    intro l hl
    rcases H with h|h
    · rw [show wz * mono (l-(r+1)) l 0 0 * S.B.r l * coeffs S.A i =
          wz * S.B.r l * (mono (l-(r+1)) l 0 0 * coeffs S.A i) by ac_rfl]
      apply h.vanB
      apply shift_mem (coeffA_mem (.inl h) i)
      unfold testB faceA; intros; omega
    · simp [zero_tail S.B h.dimB]
  rw [test,← add_zero (M G _),← z,← map_add]
  congr 1
  unfold bil corr totalD totalX
  rw [step (stopA H) i,step (stopB H) i,shift_next (stopA H) r,shift_next (stopB H) r]
  unfold xi eta wz
  ring_nf
  simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero,
    show (4 : Poly a b) = 0 by rw [show (4 : Poly a b) = 2+2 by ring,CharTwo.add_self_eq_zero]]

theorem direct_end (H : Lift G S ∨ Central G S) (hn : 0 < n) :
    M G (xi * bil S 0 n) = test G S 0 (totalY S n) := by
  have z : M G (wz * shift S.A n * S.B.r 0) = 0 := by
    apply shift_test hn
    intro l hl
    rcases H with h|h
    · exact h.mixA _ _ _ (by omega) le_rfl
    · simp [zero_tail S.B h.dimB]
  rw [test,← add_zero (M G _),← z,← map_add]
  congr 1
  simp only [bil,totalX,totalY,eta,xi,wz,shift_zero]
  ring_nf
  simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]

theorem direct (H : Lift G S ∨ Central G S) (hj : 0 < j) :
    ∑ r ∈ range (2*j), test G S (r+1) (totalD S (2*j-(r+1))) =
      M G (xi * (mono 0 1 0 0 * (shift S.A j)^2 + mono 0 0 0 1 * (shift S.B j)^2)) +
      test G S 0 (totalY S (2*j)) := by
  have h := center (fun k => bil S k (2*j-k)) j (by
    intro p q e; rw [show 2*j-p=q by omega,show 2*j-q=p by omega]; unfold bil; ring)
  rw [sum_range_succ',Nat.sub_zero,show 2*j-j=j by omega] at h
  have c := mirror (fun r => corr S r (2*j-(r+1))) j (by
    intro p q e
    rw [show 2*j-(p+1)=q by omega,show 2*j-(q+1)=p by omega]
    unfold corr; ring)
  have d : bil S j j = mono 0 1 0 0 * (shift S.A j)^2 + mono 0 0 0 1 * (shift S.B j)^2 := by
    simp [bil,totalX,eta,mono,CharTwo.add_sq]
    ring_nf
    simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]
  simp only [direct_term H]
  rw [← map_sum,← mul_sum,sum_add_distrib,c,add_zero,← d,← h,mul_add,map_add,
    direct_end H (by omega),add_assoc,CharTwo.add_self_eq_zero,add_zero]

end
end Harborth.OddGrid.Slot.First
end

/-! ### FirstBox -/
section
namespace Harborth.OddGrid.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b r j m n u v' : ℕ} {G : B1 a b 1} {S : System a b}
variable {f g : Poly a b}

def rectB (m n u v : ℕ) : Pred := fun x y s t => x≤ m ∧ y≤n ∧ s≤u ∧ t≤v

theorem remove (h : f ∈ span a b (rectB m n u v')) (d : wz ∣ f) :
    ∃ g ∈ span a b (fun x y s t => x< m ∧ y< n ∧ s<u ∧ t<v'), f = wz * g := by
  obtain ⟨g,rfl⟩ := d
  refine ⟨g,span_iff.mpr ?_,rfl⟩
  intro l hl
  exact ⟨quotient_bound h l hl 0 m (fun _ k => k.1),
    quotient_bound h l hl 1 n (fun _ k => k.2.1),
    quotient_bound h l hl 2 u (fun _ k => k.2.2.1),
    quotient_bound h l hl 3 v' (fun _ k => k.2.2.2)⟩

theorem test_next {T : Tail a b} {P : ℕ → Pred}
    (van : ∀ l E, E ∈ span a b (P l) → M G (wz * T.r l * E) = 0)
    (h : f ∈ span a b (rectB m n u v')) (d : wz ∣ f)
    (k : ∀ l ≥ r, ∀ x y s t, x< m → y< n → s<u → t<v' → P (l+1) (l-r+x) (l+y) s t) :
    M G (next T r * f) = 0 := by
  obtain ⟨g,z,rfl⟩ := remove h d
  simp only [next,sum_mul,map_sum,smul_mul_assoc,map_nsmul]
  refine sum_eq_zero fun l hl => ?_
  have w := van (l+1) _ (shift_mem (x:=l-r) (y:=l) (s:=0) (t:=0) z
    (by rintro x y s t ⟨p,q,w,e⟩; simpa using k l (mem_Ico.mp hl).1 x y s t p q w e))
  rw [show mono (l-r) l 0 0 * T.r (l+1) * (wz*g) =
    wz * T.r (l+1) * (mono (l-r) l 0 0 * g) by ac_rfl,w,nsmul_zero]

theorem test_shift_A (h : f ∈ span a b (rectB a (b+1) a b)) (d : wz ∣ f)
    (L : Lift G S) (r : ℕ) : M G (shift S.A r * f) = 0 := by
  obtain ⟨g,z,rfl⟩ := remove h d
  have w (l k : ℕ) (e : k ≤ l) : M G (mono k l 0 0 * S.A.r l * (wz*g)) = 0 := by
    rw [show mono k l 0 0 * S.A.r l * (wz*g) =
      wz * S.A.r l * (mono k l 0 0 * g) by ac_rfl]
    apply L.vanA
    apply shift_mem z
    unfold testA; intros; omega
  by_cases m : r=0
  · simpa [m,mono] using w 0 0 le_rfl
  simp only [shift,if_neg m,sum_mul,map_sum,smul_mul_assoc,map_nsmul]
  exact sum_eq_zero fun l _ => by rw [w l _ (by omega),nsmul_zero]

end
end Harborth.OddGrid.Slot.First
end

/-! ### FirstResidue -/
section
namespace Harborth.OddGrid.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b r j m n u v' : ℕ} {G : B1 a b 1} {S : System a b}
variable {f g : Poly a b}

def sym (f : Poly a b) := f + rho f
def residue (f g : Poly a b) := theta * sym g + X 1 * xi * (f + rev f)

theorem sym_dvd (f : Poly a b) : xi ∣ sym f := by
  induction f using by_mono with
  | h x y s t =>
    have l := dvd_add (factor (X 0 : Poly a b) (X 2) x s 0) (factor (X 0) (X 2) s x 0)
    rw [add_comm s x,add_add_add_comm,CharTwo.add_self_eq_zero,add_zero] at l
    rw [sym,rho_mono]
    convert dvd_mul_of_dvd_right l (X 1^y * X 3^t) using 1
    · rfl
    unfold mono; ring
  | z => simp [sym]
  | add _ _ i k => rw [sym,map_add,add_add_add_comm]; exact dvd_add i k
  | scale _ _ i =>
    rw [sym,map_smul,← smul_add,smul_eq_C_mul]
    exact dvd_mul_of_dvd_right i _

theorem py_rho_base (u : Poly a b) : py 0 (rho u) = rho (py 0 u) := by
  induction u using by_mono with
  | h => rw [rho_mono]; simp only [py,onMono_apply,rho_mono]
  | z => simp
  | add _ _ i k => simp only [map_add,i,k]
  | scale _ _ i => simp only [map_smul,i]

theorem sym_restrict (h : py 0 f = py 0 g) : wz ∣ sym f + sym g := by
  apply double_dvd (dvd_add (sym_dvd _) (sym_dvd _))
  simpa only [sym,map_add,py_rho_base,h,CharTwo.add_self_eq_zero,add_zero] using py_dvd (sym f + sym g)

theorem residue_dvd (h : py 0 f = py 0 g) : wz ∣ residue f g := by
  have v : eta ∣ rho f + rev f := by
    simpa only [map_add,py_rho_base,py_rev,CharTwo.add_self_eq_zero,add_zero] using py_dvd (rho f + rev f)
  have t : wz ∣ theta * sym f + X 1 * xi * (f + rev f) := by
    have k := mul_dvd_mul (sym_dvd f) (dvd_refl (eta : Poly a b))
    have l := mul_dvd_mul (dvd_refl (xi : Poly a b)) v
    convert dvd_add (dvd_mul_of_dvd_left k (X 2)) (dvd_mul_of_dvd_left l (X 1)) using 1
    · rfl
    unfold sym theta xi eta Slot.v
    ring_nf
    simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]
  have m := dvd_add (dvd_mul_of_dvd_right (sym_restrict h) theta) t
  rw [mul_add,add_add_add_comm,CharTwo.add_self_eq_zero,zero_add] at m
  exact m

theorem sym_mem (h : f ∈ span a b (rectB m n m v')) : sym f ∈ span a b (rectB m n m v') := by
  apply Submodule.add_mem _ h
  apply span_map rho.toLinearMap h
  intro x y s t k
  rw [AlgHom.toLinearMap_apply,rho_mono]
  apply mono_mem; unfold rectB at *; omega

theorem residue_mem
    (h : f ∈ span a b (rectB m n m n)) (k : g ∈ span a b (rectB m u m v'))
    (le : n ≤ u) (lt : n ≤ v'+1) :
    residue f g ∈ span a b (rectB (m+1) (u+1) (m+1) (v'+1)) := by
  have q : (theta : Poly a b) ∈ span a b (rectB 1 1 1 1) := by
    rw [show (theta : Poly a b) = mono 1 1 0 0 + mono 0 0 1 1 by simp [theta,mono,Slot.v]]
    exact Submodule.add_mem _ (mono_mem (by unfold rectB; decide)) (mono_mem (by unfold rectB; decide))
  have w : (X 1 * xi : Poly a b) ∈ span a b (rectB 1 1 1 0) := by
    rw [show (X 1 : Poly a b) = mono 0 1 0 0 by simp [mono]]
    apply shift_mem xi_mem
    unfold rectB; intros; omega
  have l : f + rev f ∈ span a b (rectB m n m n) :=
    Submodule.add_mem _ h (span_rev h (by unfold rectB; intros; omega))
  exact Submodule.add_mem _ (span_mul q (sym_mem k) (by unfold rectB; intros; omega))
    (span_mul w l (by unfold rectB; intros; omega))

theorem eval_step {T : Tail a b} (h : stop T) (r : ℕ) (f g : Poly a b) :
    M G (shift T r * sym g) + M G (xi * shift T (r+1) * (f + rev f)) =
    M G (coeffs T r * sym g) + M G (next T r * residue f g) := by
  rw [← map_add,← map_add,step h r,shift_next h r]
  congr 1
  unfold residue
  ring

end
end Harborth.OddGrid.Slot.First
end
