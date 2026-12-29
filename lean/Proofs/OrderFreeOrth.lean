import OrderFreeMoment
namespace Harborth.OrderFree
open Harborth.Paper1 Finset
noncomputable section
variable {K : Type} [Field K] {N M d k n : ℕ} {A : Axis N} {P : Axis M}
variable {u : Fin N → K} {s : Fin M → K} (X : Tests A u d) (Y : Tests P s k)

def OK (A : Axis N) (P : Axis M) (lt : Prop) (Z : Arr K N M) : Prop :=
  pair Z (residue A P K) = 0 ∧ pair Z (pathMask A P K) = pair Z (mask A P K) ∧
    (lt → pair Z (mask A P K) = 0)

theorem OK.add {lt} {Z W : Arr K N M} (z : OK A P lt Z) (w : OK A P lt W) :
    OK A P lt (Z+W) := by
  have q (B : Arr K N M) : pair (Z+W) B = pair Z B + pair W B := by
    simp [pair,add_mul,sum_add_distrib]
  exact ⟨by rw [q,z.1,w.1,zero_add], by rw [q,q,z.2.1,w.2.1],
    fun h => by rw [q,z.2.2 h,w.2.2 h,zero_add]⟩

theorem OK.smul {lt} {Z : Arr K N M} (z : OK A P lt Z) (c : K) :
    OK A P lt (c • Z) := by
  have q (B : Arr K N M) : pair (c • Z) B = c * pair Z B := by
    simp [pair,mul_assoc,mul_sum]
  exact ⟨by rw [q,z.1,mul_zero], by rw [q,q,z.2.1], fun h => by rw [q,z.2.2 h,mul_zero]⟩

theorem OK.sum {lt} {I : Type} [Fintype I] (Z : I → Arr K N M)
    (ok : ∀ i, OK A P lt (Z i)) : OK A P lt (∑ i, Z i) := by
  classical
  induction (univ : Finset I) using Finset.induction_on with
  | empty => simp [OK,pair]
  | @insert i T h ih => rw [sum_insert h]; exact (ok i).add ih

variable (r w : Fin d) (a b : Fin k) (f g e h : ℕ)
theorem mixed (cap : f + h + r.val + b.val + 3 ≤ N + M) (v : Fin N → K) (y : Fin M → K) :
    pair (tensor (mon X r w f g) (mon Y a b e h)) (tensor (fun _ j => v j) (fun p _ => y p)) = 0 := by
  rw [pair_tensor]
  rcases show f+r.val+2 ≤ N ∨ h+b.val+2 ≤ M by omega with t|t
  · rw [skipL X r w f g t v,zero_mul]
  · rw [skipR Y a b e h t y,mul_zero]

theorem mixed' (cap : g + e + w.val + a.val + 3 ≤ N + M) (v : Fin N → K) (y : Fin M → K) :
    pair (tensor (mon X r w f g) (mon Y a b e h)) (tensor (fun i _ => v i) (fun _ q => y q)) = 0 := by
  rw [pair_tensor]
  rcases show g+w.val+2 ≤ N ∨ e+a.val+2 ≤ M by omega with t|t
  · rw [skipR X r w f g t v,zero_mul]
  · rw [skipL Y a b e h t y,mul_zero]

theorem mon_ok (hN : N = 2*n) (hm : M = 2*n ∧ k = n ∨ M = 2*n+1 ∧ k = n+1)
    (hd : d = n) (hn : 2 ≤ n)
    (fg : f+g ≤ 2*n-1) (eh : e+h ≤ 2*n-1) (fh : f+h ≤ 2*n-1) (ge : g+e ≤ 2*n-1) :
    OK A P (r < w ∧ a < b) (tensor (mon X r w f g) (mon Y a b e h)) := by
  have m := mixed X Y r w a b f g e h (by omega)
  have m' := mixed' X Y r w a b f g e h (by omega)
  have i := both X r w f g (by omega)
  have j := both Y a b e h (by omega)
  refine ⟨?_,?_,?_⟩
  · simp only [residue,pair_add]
    rw [m' (A.sideBit K) (P.sideBit K), m (A.sideBit K) (P.sideBit K)]
    simp only [pair_tensor,i,j,zero_mul,mul_zero,add_zero]
  · rw [pathMask,pair_add,pair_add,m (A.atBase K) (fun p => P.sideBit K p + 1),
      m' (fun i => 1 + A.sideBit K i) (P.atBase K),add_zero,add_zero]
  · rintro ⟨rlt,alt⟩
    have eq : mask A P K = tensor (fun _ j => A.sideBit K j) (P.bit K) +
        tensor (A.bit K) (fun _ q => P.sideBit K q) := rfl
    rw [eq,pair_add,pair_tensor,pair_tensor,oneSide X r w f g (by omega) rlt,
      oneSide Y a b e h (by omega) alt,zero_mul,mul_zero,add_zero]

end
end Harborth.OrderFree
