import TwoEven47InjectDirect
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 (B1 K A s u)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ}
variable {G : B1 a b} {S : Tail a b} {J f : Poly a b} {i u w : ℕ}
theorem free_step (H : Regular G S) {i x y s t : ℕ}
    (hs : s+1 < a) (ht : t < b) :
    phi G S ⟨i,x,y,s,t⟩ = phi G S ⟨i+1,x,y,s+1,t+1⟩ := by
  have k : xi * S.e i * mono x y s t ∈ span a b (fun _ _ s t => s+1 < 2*a ∧ t+1 < 2*b) := by
    have hx : (xi : Poly a b) ∈ span a b (fun _ _ s t => s ≤ 1 ∧ t = 0) := by
      rw [show (xi : Poly a b) = mono 1 0 0 0 + mono 0 0 1 0 by simp [xi,mono]]
      exact Submodule.add_mem _ (mono_mem (by decide)) (mono_mem (by decide))
    have m : xi * S.e i ∈ span a b (fun _ _ s t => s ≤ a ∧ t < b) :=
      span_mul hx (H.size i) (by unfold dim; intros; omega)
    exact span_mul m (mono_mem (P:=fun _ _ r w => r+1 < a ∧ w < b) ⟨hs,ht⟩) (by intros; omega)
  simp only [phi]
  rw [S.recurs i,mul_add,add_mul,map_add,free_target G k,zero_add]
  congr 1
  simp only [mono,v,pow_succ]; ring

theorem many_steps (H : Regular G S) {l x y s t j : ℕ}
    (hs : s+j<a) (ht : t+j≤b) :
    phi G S ⟨l,x,y,s,t⟩ = phi G S ⟨l+j,x,y,s+j,t+j⟩ := by
  induction j with
  | zero => rfl
  | succ j ih =>
    exact (ih (by omega) (by omega)).trans
      (free_step H (by omega) (by omega))


theorem other (H : Core G S J) :
    J + S.r 0 ∈ span a b (fun x y s t => grade a b 0 s t x y) := by
  have k : J + S.r 0 = center S J + rev (S.r 0) := by
    rw [center,← add_assoc,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  rw [k]
  exact Submodule.add_mem _ (span_mono (by intros; exact ⟨0,by omega⟩) H.cen)
    (span_rev (r_mem H.toRegular 0) (by intros; assumption))

theorem second (H : Core G S J) (hu : u < i) (hw : w < i)
    (kill : ∀ q, high a b i u w q → phi G S q = 0) :
    M G (xi * L u w * S.r (2*i) * (J + S.r 0)) = 0 := by
  apply M_mul_span (other H)
  rintro x y s t ⟨d,k⟩
  rw [mul_right_comm xi,mul_assoc (xi * _), L,mono_mul]
  refine (many_steps H.toRegular (l:=2*i) (x:=2*u+x) (y:=2*w+y) (s:=0+s)
    (t:=1+t) (j:=d) (by omega) (by omega)).trans ?_
  apply kill
  simp only [high,Index.ok,box,Index.D,Index.n]; omega

theorem third (H : Core G S J) (hu : u < i) (hw : w < i)
    (kill : ∀ q, high a b i u w q → phi G S q = 0) :
    M G (xi * rev (L u w) * S.r 0 * rev (S.r (2*i))) = 0 := by
  have k : rev (S.r (2*i)) ∈ span a b (fun x y s t => grade a b (2*i) s t x y) :=
    span_rev (r_mem H.toRegular _) (by intros; assumption)
  apply M_mul_span k
  rintro x y s t ⟨d,m⟩
  rw [mul_right_comm xi,mul_assoc (xi * _), L,rev_mono,mono_mul]
  refine (many_steps H.toRegular (l:=0) (x:=0+x) (y:=1+y) (s:=2*u+s)
    (t:=2*w+t) (j:=d+1) (by omega) (by omega)).trans ?_
  apply kill
  simp only [high,Index.ok,box,Index.D,Index.n]; omega

set_option maxHeartbeats 800000 in
theorem last_free (H : Core G S J) (hu : u < i) (hw : w < i) :
    M G (xi * rev (L u w) * (J + S.r 0) * rev (S.r (2*i))) = 0 := by
  apply free_target
  have k : xi * rev (L u w) ∈ span a b (fun _ _ s t => s ≤ 1+2*u ∧ t = 2*w) := by
    rw [mul_comm xi,L,rev_mono]
    apply shift_mem xi_mem; intros; omega
  have m : xi * rev (L u w) * (J + S.r 0) ∈ span a b
      (fun _ _ s t => s ≤ a+2*u ∧ t < b+2*w) :=
    span_mul k (other H) (by rintro _ _ _ _ _ _ _ _ _ ⟨d,h⟩; omega)
  have n : rev (S.r (2*i)) ∈ span a b (fun _ _ s t => s+2*i<a ∧ t+2*i<b) :=
    span_rev (r_mem H.toRegular _) (by rintro _ _ _ _ ⟨d,h⟩; omega)
  exact span_mul m n (by intros; omega)

#print axioms second
#print axioms third
#print axioms last_free
end
end Harborth.TwoEven47.Inject
