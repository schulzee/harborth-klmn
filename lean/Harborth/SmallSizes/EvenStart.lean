import Harborth.EvenGrid.Complete

/-!
# Small sizes: the even grid with a part of size two, start
The central space for a grid `2a × 2` and its tests. Paper: Sections `sec:small` and `sec:even`.
-/

namespace Harborth.EvenGrid.Inject
open Harborth.Common MvPolynomial Finset
noncomputable section
variable {a b : ℕ}
set_option maxHeartbeats 900000

theorem diag_of_gridPos (ha : 1 ≤ a) (hb : 1 ≤ b) {f : Poly a b}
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

namespace Harborth.EvenGrid.Inject
open Harborth.Common (B1 K A s u)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ} {G : B1 a b} {D : Poly a b} {U V T : Tail a b}
set_option maxHeartbeats 700000

theorem start_idPos (ha : 1 ≤ a) (hb : 1 ≤ b)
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

namespace Harborth.EvenGrid.Inject
open Harborth.Common (B1 K)
open MvPolynomial
noncomputable section
variable {a b : ℕ} {G : B1 a b} {D : Poly a b}

lemma central_reversePos (ha : 1 ≤ a) (hb : 1 ≤ b) (hv : Vanish G D)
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

theorem central_nonmaxPos (ha : 1 ≤ a) (hb : 1 ≤ b) (hv : Vanish G D) (hr : rev D = D)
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
  rw [central_reversePos ha hb hv hr hf hx hy h k]
  by_cases u : x+1<a
  · exact hs s t x y h k u hy
  exact ht s t x y h k hx (by omega)

end
end Harborth.EvenGrid.Inject

namespace Harborth.EvenGrid.Inject
open Harborth.Common (B1 K A s u)
open MvPolynomial Finset
noncomputable section
variable {a b : ℕ} {G : B1 a b} {J N : Poly a b}
set_option maxHeartbeats 700000

theorem half_calcPos (_ha : 1 ≤ a) (_hb : 1 ≤ b) {G : B1 a b} {J N : Poly a b}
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
