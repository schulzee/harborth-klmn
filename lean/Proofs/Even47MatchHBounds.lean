import Even47MatchRows
import Even47MatchColumn
import Even47SwapH

/-! L9.22. The total row degree in row_difference alone does not bound
the target degree tightly enough. Track the target exponent throughout
the same polynomial division. -/
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support Harborth.EvenStage.General
noncomputable section
variable {a d i j n t c : ℕ} {D : B1 a d} {ha : 0 < a} {J : Slot a d}
set_option maxHeartbeats 1200000

def rowBound (a n k : ℕ) (e : Powers) := rowLow a n e ∧ e.y ≤ k

theorem low_raise_y {n l k : ℕ} (h : J ∈ spanOf (rowBound l n k)) :
    wSlot a d * J ∈ spanOf (rowBound (l+1) (n+1) (k+1)) := by
  induction h using Submodule.span_induction with
  | mem _ he =>
    obtain ⟨e,he,rfl⟩ := he
    have eq : wSlot a d * mono e =
        mono ⟨e.u,e.s+1,e.v,e.y⟩ + mono ⟨e.u,e.s,e.v,e.y+1⟩ := by
      funext j l q r
      simp only [wSlot,mono,Pi.mul_apply,Pi.add_apply,pow_succ]; ring
    rw [eq]
    apply Submodule.add_mem <;> apply mon_mem <;> simp only [rowBound,rowLow] at * <;> omega
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx

theorem poly_steps_y (a d l i m k : ℕ) :
    wSlot a d ^ i * (source a d l * rowPoly a d (m+i) k) +
    source a d (l+i) * rowPoly a d m k ∈ spanOf (rowBound (l+i) (l+k+i) (k+i)) := by
  induction i generalizing m with
  | zero =>
    rw [pow_zero,one_mul,Nat.add_zero,Nat.add_zero]
    have z (x : Slot a d) : x+x=0 := by funext b p t r;exact CharTwo.add_self_eq_zero _
    rw [Nat.add_zero m,z];exact Submodule.zero_mem _
  | succ i ih =>
    have z : source a d (l+i) * (wSlot a d * rowPoly a d (m+1) k +
        source a d 1 * rowPoly a d m k) ∈ spanOf (rowBound (l+i+1) (l+k+i+1) (k+i+1)) := by
      rw [poly_slide,mul_smul_comm]
      apply Submodule.smul_mem
      rw [show source a d (l+i) * mono ⟨0,0,0,k+1⟩ = mono ⟨0,l+i,0,k+1⟩ by
        funext b p t r; simp [source,mono]]
      exact mon_mem _ ⟨⟨rfl,rfl,by dsimp;omega,by dsimp;omega⟩,by dsimp;omega⟩
    have t := Submodule.add_mem _ (low_raise_y (ih (m+1))) z
    rw [mul_add,mul_add (source _ _ _),← add_assoc,add_assoc (_ * (_ ^ _ * _)),
      mul_left_comm (source a d (l+i)) (wSlot a d)] at t
    have cancel (x : Slot a d) : x+x=0 := by funext b p t r;exact CharTwo.add_self_eq_zero _
    rw [cancel,add_zero,← mul_assoc (source _ _ _),
      show source a d (l+i) * source a d 1 = source a d (l+i+1) by
        funext b p t r;simp [source,mono,pow_succ],
      ← mul_assoc (wSlot a d),← pow_succ',show m+1+i=m+i.succ by omega] at t
    exact t

theorem row_difference_y (a d i t : ℕ) (hi : i ≤ a) :
    wSlot a d ^ i * matchTail a d i (a-1+t) + rightTail a d i (a-1+t) ∈
      spanOf (rowBound a (a-1+t-i-1) t) := by
  let n := a-1+t
  by_cases hn : a+i < n
  · change wSlot a d ^ i * matchTail a d i n + rightTail a d i n ∈ _
    rw [match_poly a d i n hi hn,← rowFactor_succ]
    have eq : rowFactor a d (i+1) n = source a d a * rowPoly a d (i+1) (n-a-i-1) := by
      funext k r b t
      simp [rowFactor,source,mono,rowPoly,atomPart,show i+1 ≤ n-a by omega,Nat.sub_sub,Nat.add_assoc]
    rw [eq]
    have h := poly_steps_y a d (a-i) i (i+1) (n-a-i-1)
    rw [Nat.sub_add_cancel hi,show a-i+(n-a-i-1)+i=n-i-1 by omega] at h
    refine Submodule.span_le.mpr ?_ h
    rintro _ ⟨e,he,rfl⟩
    exact mon_mem e ⟨he.1,he.2.trans (by omega)⟩
  · simp [matchTail,rightTail,show a-1+t-a-i=0 by omega]


#print axioms row_difference_y

theorem match_product {P Q R : Powers → Prop} {X Y : Slot a d}
    (hx : X ∈ spanOf P) (hy : Y ∈ spanOf Q)
    (h : ∀ e, P e → ∀ f, Q f → R ⟨e.u+f.u,e.s+f.s,e.v+f.v,e.y+f.y⟩) :
    X * Y ∈ spanOf R := by
  induction hx using Submodule.span_induction with
  | mem _ he =>
    obtain ⟨e,he,rfl⟩ := he
    induction hy using Submodule.span_induction with
    | mem _ hf =>
      obtain ⟨f,hf,rfl⟩ := hf
      convert (mon_mem _ (a:=a) (d:=d) (h e he f hf)) using 1
      funext k p b r; simp only [mono,Pi.mul_apply,pow_add];ring
    | zero => rw [mul_zero];exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hx
  | zero => rw [zero_mul];exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [add_mul];exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [smul_mul_assoc];exact Submodule.smul_mem _ c hx

theorem match_ztail (a d c j : ℕ) :
    zSlot a d * leftTail a d (j+1) (d-1+c) ∈
      spanOf (fun e => e.v ≤ c ∧ e.s = 0 ∧ e.y = 0) := by
  rw [leftTail,mul_sum]
  apply Submodule.sum_mem
  intro b hb
  rw [mem_range] at hb
  rw [mul_smul_comm]; apply Submodule.smul_mem
  generalize d-1+c-2*(j+1)-b = n
  rw [show zSlot a d * mono ⟨n,0,b,0⟩ =
      mono ⟨n+1,0,b,0⟩ + mono ⟨n,0,b+1,0⟩ by
    funext k p x y; simp only [zSlot,mono,Pi.mul_apply,Pi.add_apply,pow_succ];ring]
  apply Submodule.add_mem <;> apply mon_mem <;> refine ⟨?_,rfl,rfl⟩ <;> dsimp <;> omega

theorem match_bounds (g : Ready D ha i J) (hi : i ≤ a) (ht : 0 < t) (c j : ℕ) :
    (wSlot a d ^ i * matchTail a d i (a-1+t) + rightTail a d i (a-1+t)) *
        rowBandSlot a d (a-1+t) (wSlot a d ^ i * J) *
        (zSlot a d * leftTail a d (j+1) (d-1+c)) ∈
      spanOf (fun e => e.s < a ∧ e.v < d+c ∧ e.y+1 < a) := by
  have h := match_product (R:=fun e => e.s < a ∧ e.v < d ∧ e.y+1 < a)
    (row_difference_y a d i t hi) (rowBandSlot_caps g.original ht) (by
      intro e he f hf
      simp only [rowBound,rowLow] at he
      simp only;omega)
  exact match_product h (match_ztail a d c j) (by intro e he f hf; simp only; omega)

#print axioms match_bounds
end
end Harborth.Even47.Ordered
