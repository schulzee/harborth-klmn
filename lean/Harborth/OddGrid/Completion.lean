import Harborth.OddGrid.Residue

/-!
# Injectivity for an odd grid: Completion
Paper: Section `sec:odd`, Proposition `prop:inj`.
Parts: FirstFaceA, FirstFaceB, FirstEdge, FirstCorrection, TransferCompletion,
TransferCompletionRec, TransferCompletionBound, .... Last result: `reflected`.
-/

/-! ### FirstFaceA -/
section
namespace Harborth.OddGrid.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b r j m n u v' : ℕ} {G : B1 a b 1} {S : System a b}
variable {f g : Poly a b}

def diff (G : B1 a b 1) (T : Tail a b) (r : ℕ) (f : Poly a b) :=
  M G (shift T r * sym f) + M G (xi * shift T (r+1) * (f + rev f))

theorem diff_add (G : B1 a b 1) (T : Tail a b) (r : ℕ) (f g : Poly a b) :
    diff G T r (f+g) = diff G T r f + diff G T r g := by
  simp only [diff,sym,rev,map_add,mul_add]; ac_rfl

theorem diff_scale (G : B1 a b 1) (T : Tail a b) (r : ℕ) (c : K a b) (f : Poly a b) :
    diff G T r (c • f) = c • diff G T r f := by
  simp only [diff,sym,rev,map_smul,← smul_add,mul_smul_comm]

theorem basic_A (H : Lift G S ∨ Central G S) (r : ℕ) : Basic G (shift S.A r) := by
  have z (l k : ℕ) (e : k ≤ l) : Basic G (mono k l 0 0 * S.A.r l) := by
    intro x y s t hx hy hs ht
    rw [show wz * (mono k l 0 0 * S.A.r l) * mono x y s t =
        wz * S.A.r l * (mono k l 0 0 * mono x y s t) by ac_rfl,mono_mul]
    rcases H with L|C
    · exact L.vanA _ _ (mono_mem (by unfold testA; omega))
    · exact C.vanA _ _ (mono_mem (by omega))
  intro x y s t hx hy hs ht
  by_cases m : r=0
  · simpa [m,mono] using z 0 0 le_rfl x y s t hx hy hs ht
  simp only [shift,if_neg m,mul_sum,sum_mul,map_sum,mul_smul_comm,smul_mul_assoc,map_nsmul]
  exact sum_eq_zero fun l _ => by rw [z l _ (by omega) x y s t hx hy hs ht,nsmul_zero]

theorem basic_remove (h : Basic G g) (k : f ∈ span a b (rectB a b a b)) (d : wz ∣ f) :
    M G (g*f) = 0 := by
  obtain ⟨w,p,rfl⟩ := remove k d
  rw [mul_left_comm,← mul_assoc]
  exact span_test p (fun x y s t e => h x y s t e.1 e.2.1 e.2.2.1 e.2.2.2)

def permitted (G : B1 a b 1) (S : System a b) : Pred := fun x y s t =>
  x≤a ∧ s≤a ∧ y≤b ∧ t≤b ∧ (y+t=2*b → x<a ∧ s<a) ∧
  (¬ Lift G S → x<a ∧ s<a ∧ y+t<2*b)

set_option maxHeartbeats 900000 in
theorem diff_A_one (H : Lift G S ∨ Central G S) (ha : 2 ≤ a) (hb : 2 ≤ b)
    {x y s t : ℕ} (k : permitted G S x y s t) (r : ℕ) :
    diff G S.A r (mono x y s t) = 0 := by
  let z := min t (b-1)
  let w := y+t-z
  let B : Poly a b := mono x y s t
  let C : Poly a b := mono x w s z
  unfold permitted at k
  have h : py 0 B = py 0 C := by
    simp only [B,C,py,onMono_apply,show w+z=y+t by unfold w z; omega]
  have h₀ : B ∈ span a b (rectB a b a b) := mono_mem (by unfold rectB; omega)
  have h₁ : C ∈ span a b (rectB a (b+1) a (b-1)) :=
    mono_mem (by unfold rectB w z; omega)
  have e : M G (shift S.A r * sym B) = M G (shift S.A r * sym C) := by
    apply CharTwo.add_eq_zero.mp
    rw [← map_add,← mul_add]
    by_cases L : Lift G S
    · exact test_shift_A (Submodule.add_mem _ (sym_mem (span_mono (by unfold rectB; intros; omega) h₀))
        (sym_mem (span_mono (by unfold rectB; intros; omega) h₁))) (sym_restrict h) L r
    · exact basic_remove (basic_A H r) (Submodule.add_mem _ (sym_mem h₀)
        (sym_mem (mono_mem (by unfold rectB w z; have := k.2.2.2.2.2 L; omega)))) (sym_restrict h)
  have d : M G (coeffs S.A r * sym C) = 0 :=
    free_target G (span_mul (coeffA_mem H r) (sym_mem h₁) (by unfold faceA rectB; intros; omega))
  have q : M G (next S.A r * residue B C) = 0 := by
    by_cases L : Lift G S
    · by_cases top : y+t=2*b
      · have p := k.2.2.2.2.1 top
        have m : B ∈ span a b (rectB (a-1) b (a-1) b) := mono_mem (by unfold rectB; omega)
        have n : C ∈ span a b (rectB (a-1) (b+1) (a-1) (b-1)) :=
          mono_mem (by unfold rectB w z; omega)
        exact test_next L.vanA (residue_mem m n (by omega) (by omega)) (residue_dvd h)
          (by unfold testA; intros; omega)
      have n : C ∈ span a b (rectB a b a (b-1)) := mono_mem (by unfold rectB w z; omega)
      exact test_next L.vanA (residue_mem h₀ n (by omega) (by omega)) (residue_dvd h)
        (by unfold testA; intros; omega)
    · have p := k.2.2.2.2.2 L
      have m : B ∈ span a b (rectB (a-1) b (a-1) b) := mono_mem (by unfold rectB; omega)
      have n : C ∈ span a b (rectB (a-1) b (a-1) (b-1)) := mono_mem (by unfold rectB w z; omega)
      exact test_next (H.resolve_left L).vanA (residue_mem m n (by omega) (by omega))
        (residue_dvd h) (by intros; omega)
  rw [diff,e,eval_step (stopA H),d,q,zero_add]

theorem diff_A (H : Lift G S ∨ Central G S) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (k : f ∈ span a b (permitted G S)) (r : ℕ) : diff G S.A r f = 0 := by
  induction k using Submodule.span_induction with
  | mem f m => obtain ⟨_,_,_,_,p,rfl⟩ := m; exact diff_A_one H ha hb p r
  | zero => simp [diff,sym,rev]
  | add _ _ _ _ i l => rw [diff_add,i,l,add_zero]
  | smul _ _ _ i => rw [diff_scale,i,smul_zero]

end
end Harborth.OddGrid.Slot.First
end

/-! ### FirstFaceB -/
section
namespace Harborth.OddGrid.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b r j m n u v' : ℕ} {G : B1 a b 1} {S : System a b}
variable {f g : Poly a b}

set_option maxHeartbeats 900000 in
theorem test_v (H : Lift G S ∨ Central G S) (r : ℕ) (m : g ∈ central a b) :
    M G (next S.B r * (wz * (v*g))) = M G (coeffs S.B r * (wz*g)) := by
  have u : Basic G (X 0 * shift S.B (r+1)) := by
    intro x y s t hx hy hs ht
    rw [show wz * (X 0 * shift S.B (r+1)) * mono x y s t =
      wz * shift S.B (r+1) * mono (x+1) y s t by simp [mono,pow_succ]; ring]
    apply shift_test (by omega)
    intro l hl
    rcases H with h|h
    · rw [show wz * mono (l-(r+1)) l 0 0 * S.B.r l * mono (x+1) y s t =
          wz * S.B.r l * (mono (l-(r+1)) l 0 0 * mono (x+1) y s t) by ac_rfl,mono_mul]
      apply h.vanB
      apply mono_mem
      unfold testB; omega
    · simp [zero_tail S.B h.dimB]
  have z (F : Poly a b) (p : Basic G F) : M G (F * (wz*g)) = 0 := by
    rw [mul_left_comm,← mul_assoc]
    exact span_test m (fun x y s t e => p x y s t e.1 e.2.1 e.2.2.1 e.2.2.2)
  have w := congrArg₂ (· + ·) (z _ (basic_shift_B H r)) (z _ u)
  rw [← map_add,step (stopB H) r,shift_next (stopB H),add_zero] at w
  apply CharTwo.add_eq_zero.mp
  rw [← map_add]
  apply Eq.trans _ w
  congr 1
  unfold theta
  ring_nf
  simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]

theorem diff_B_inner (H : Lift G S ∨ Central G S) (r : ℕ)
    (d : f ∈ span a b (rectB (a-1) b (a-1) b)) (ha : 2 ≤ a) :
    diff G S.B r f = 0 := by
  have z : M G (coeffs S.B r * sym f) = 0 :=
    free_target G (span_mul (coeffB_mem H r) (sym_mem d) (by unfold faceB rectB; intros; omega))
  have q : M G (next S.B r * residue f f) = 0 := by
    rcases H with h|h
    · exact test_next h.vanB (residue_mem d d le_rfl (by omega)) (residue_dvd rfl)
        (by unfold testB; intros; omega)
    · simp [next,zero_tail S.B h.dimB]
  rw [diff,eval_step (stopB H),q,z,add_zero]

set_option maxHeartbeats 1200000 in
theorem diff_B_top (H : Lift G S ∨ Central G S) (r : ℕ)
    {x y s t : ℕ} (p : faceB a b j x y s t) (hs : s=a) :
    diff G S.B r (X 3 * mono x y s t) = M G (X 1 * coeffs S.B r * mono x y s t) := by
  unfold faceB at p
  let B : Poly a b := mono x y s t
  let D : Poly a b := X 3 * B
  let Z : Poly a b := mono x y (s-1) t
  have zd : Z ∈ central a b := mono_mem (by omega)
  have bz : X 2 * Z = B := by
    unfold Z B mono
    rw [show (X 2 : Poly a b)^s = X 2^(s-1) * X 2 by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
    ring
  have h : D ∈ span a b (rectB (a-1) b a b) := by
    rw [show D = mono x y s (t+1) by unfold D B; simp [mono,pow_succ]; ring]
    exact mono_mem (by unfold rectB; omega)
  have rD : rho D ∈ span a b (rectB a b (a-1) b) := by
    apply span_map rho.toLinearMap h
    intro x y s t m
    rw [AlgHom.toLinearMap_apply,rho_mono]
    exact mono_mem (by unfold rectB at *; omega)
  have vD : rev D ∈ span a b (rectB a b (a-1) b) := span_rev h (by unfold rectB; intros; omega)
  have k : residue D D + wz * (v*Z) =
      X 0 * eta * D + theta * rho D + X 1 * xi * rev D := by
    unfold residue sym theta eta xi wz v
    generalize rho D = U
    generalize rev D = W
    unfold D
    rw [← bz]
    ring_nf
    simp [show (3 : Poly a b) = 1 by rw [show (3 : Poly a b) = 2+1 by ring,show (2 : Poly a b) = 0 from CharTwo.two_eq_zero,zero_add],show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]
  have m : residue D D + wz * (v*Z) ∈ span a b (rectB (a+1) (b+1) a (b+1)) := by
    have xη : (X 0 * eta : Poly a b) ∈ span a b (rectB 1 1 0 1) := by
      rw [show (X 0 * eta : Poly a b) = mono 1 1 0 0 + mono 1 0 0 1 by simp [mono,eta,mul_add]]
      exact Submodule.add_mem _ (mono_mem (by unfold rectB; decide)) (mono_mem (by unfold rectB; decide))
    have th : (theta : Poly a b) ∈ span a b (rectB 1 1 1 1) := by
      rw [show (theta : Poly a b) = mono 1 1 0 0 + mono 0 0 1 1 by simp [theta,mono,Slot.v]]
      exact Submodule.add_mem _ (mono_mem (by unfold rectB; decide)) (mono_mem (by unfold rectB; decide))
    have yξ : (X 1 * xi : Poly a b) ∈ span a b (rectB 1 1 1 0) := by
      rw [show (X 1 : Poly a b) = mono 0 1 0 0 by simp [mono]]
      apply shift_mem xi_mem
      unfold rectB; intros; omega
    rw [k]
    exact Submodule.add_mem _ (Submodule.add_mem _ (span_mul xη h (by unfold rectB; intros; omega))
      (span_mul th rD (by unfold rectB; intros; omega))) (span_mul yξ vD (by unfold rectB; intros; omega))
  have e : M G (next S.B r * residue D D) = M G (coeffs S.B r * (wz*Z)) := by
    rw [← test_v H r zd,← CharTwo.add_eq_zero,← map_add,← mul_add]
    rcases H with L|C
    · exact test_next L.vanB m (dvd_add (residue_dvd rfl) (dvd_mul_right _ _))
        (by unfold testB; intros; omega)
    · simp [next,zero_tail S.B C.dimB]
  have z : M G (coeffs S.B r * rho D) = 0 :=
    free_target G (span_mul (coeffB_mem H r) rD (by unfold faceB rectB; intros; omega))
  have z' : M G (coeffs S.B r * (X 0 * eta * Z)) = 0 := by
    have t : X 0 * eta * Z ∈ span a b (fun _ _ s t => s<a ∧ t≤b) := by
      rw [show (X 0 * eta : Poly a b) = mono 1 1 0 0 + mono 1 0 0 1 by simp [mono,eta,mul_add],add_mul]
      exact Submodule.add_mem _ (shift_mem zd (by intros; omega)) (shift_mem zd (by intros; omega))
    exact free_target G (span_mul (coeffB_mem H r) t (by unfold faceB; intros; omega))
  rw [diff,eval_step (stopB H),e,sym,mul_add,map_add,z,add_zero]
  rw [← map_add,← add_zero (M G (_ * _ * _)),← z',← map_add]
  congr 1
  change coeffs S.B r * D + _ = X 1 * coeffs S.B r * B + _
  unfold D eta wz
  rw [← bz]
  ring_nf
  simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]

end
end Harborth.OddGrid.Slot.First
end

/-! ### FirstEdge -/
section
namespace Harborth.OddGrid.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b r j m n u v' : ℕ} {G : B1 a b 1} {S : System a b}
variable {f g : Poly a b}

set_option maxHeartbeats 900000 in
theorem diff_B_edge (H : Lift G S ∨ Central G S) (r : ℕ)
    {x y s t : ℕ} (p : faceA a b j x y s t) (hx : x=a) :
    diff G S.B r (X 1 * mono x y s t) = M G (X 1 * coeffs S.B r * rev (mono x y s t)) := by
  unfold faceA at p
  let U : Poly a b := mono s y s t
  let V : Poly a b := mono s t s y
  let D : Poly a b := X 1 * mono x y s t
  have hm : U + V ∈ span a b (rectB (a-1) (b-1) (a-1) (b-1)) :=
    Submodule.add_mem _ (mono_mem (by unfold rectB; omega)) (mono_mem (by unfold rectB; omega))
  have hξ : (xi * X 1 : Poly a b) ∈ span a b (rectB 1 1 1 0) := by
    rw [mul_comm,show (X 1 : Poly a b) = mono 0 1 0 0 by simp [mono]]
    apply shift_mem xi_mem
    unfold rectB; intros; omega
  have de : eta ∣ U + V := by
    have l : py 0 U = py 0 V := by simp [py,U,V,onMono_apply,add_comm]
    simpa only [map_add,l,CharTwo.add_self_eq_zero,add_zero] using py_dvd (U+V)
  have dz : wz ∣ xi * X 1 * (U+V) := by
    rw [mul_assoc]
    exact mul_dvd_mul (dvd_refl _) (dvd_mul_of_dvd_right de _)
  have m : xi * X 1 * (U+V) ∈ span a b (rectB a b a b) :=
    span_mul hξ hm (by unfold rectB; intros; omega)
  obtain ⟨Z,mZ,e⟩ := remove m dz
  have h₁ : sym D = xi * X 1 * U := by
    rw [sym,show D = mono x (y+1) s t by unfold D; simp [mono,pow_succ]; ring,rho_mono]
    unfold U xi mono
    rw [show x=s+1 by omega,pow_succ,pow_succ,pow_succ]
    ring
  have h₂ : mono x y s t = X 0 * U := by
    change (mono x y s t : Poly a b) = _
    unfold U mono
    rw [show x=s+1 by omega,pow_succ]
    ring
  have h₃ : rev (mono x y s t) = X 2 * V := by
    rw [rev_mono]
    unfold V mono
    rw [show x=s+1 by omega,pow_succ]
    ring
  have h₄ : rev D = X 3 * (X 2 * V) := by
    unfold D rev
    rw [map_mul,rename_X,← rev,h₃]; rfl
  have rd : residue D D = wz * (v*Z) := by
    rw [residue,h₁,h₄,show wz * (v*Z) = v*(wz*Z) by ac_rfl,← e]
    unfold D theta v
    rw [h₂]
    ring_nf
    simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]
  have z : M G (coeffs S.B r * (X 0 * X 1 * V)) = 0 := by
    have mh : X 0 * X 1 * V ∈ span a b (fun _ _ s t => s<a ∧ t<b) := by
      rw [show (X 0 * X 1 : Poly a b) = mono 1 1 0 0 by simp [mono]]
      unfold V
      rw [mono_mul]; apply mono_mem; omega
    exact free_target G (span_mul (coeffB_mem H r) mh (by unfold faceB; intros; omega))
  rw [diff,eval_step (stopB H),rd,test_v H r mZ,← e,h₁,h₃,← map_add]
  rw [← zero_add (M G (X 1 * _ * _)),← z,← map_add]
  congr 1
  unfold xi
  ring_nf
  simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]

end
end Harborth.OddGrid.Slot.First
end

/-! ### FirstCorrection -/
section
namespace Harborth.OddGrid.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b r j m n u v' : ℕ} {G : B1 a b 1} {S : System a b}
variable {f g : Poly a b}

theorem coeffA_diff (H : Lift G S ∨ Central G S) (ha : 2 ≤ a)
    (r : ℕ) (m : f ∈ span a b (faceA a b j)) :
    diff G S.B r (X 1 * f) = M G (X 1 * coeffs S.B r * rev f) := by
  induction m using Submodule.span_induction with
  | mem f m =>
    obtain ⟨x,y,s,t,p,rfl⟩ := m
    by_cases h : x=a
    · exact diff_B_edge H r p h
    unfold faceA at p
    have d : X 1 * mono x y s t ∈ span a b (rectB (a-1) b (a-1) b) := by
      rw [show (X 1 : Poly a b) = mono 0 1 0 0 by simp [mono],mono_mul]
      exact mono_mem (by unfold rectB; omega)
    rw [diff_B_inner H _ d ha,rev_mono,show (X 1 : Poly a b) = mono 0 1 0 0 by simp [mono],
      mul_comm _ (coeffs S.B r),mul_assoc,mono_mul]
    symm
    have k : (mono (0+s) (1+t) (0+x) (0+y) : Poly a b) ∈
        span a b (fun _ _ s t => s<a ∧ t<b) := mono_mem (by omega)
    exact free_target G (span_mul (coeffB_mem H r) k (by unfold faceB; intros; omega))
  | zero => simp [diff,sym,rev]
  | add _ _ _ _ i l => rw [mul_add,diff_add,i,l]; simp only [rev,map_add,mul_add]
  | smul _ _ _ i => rw [mul_smul_comm,diff_scale,i]; simp only [rev,map_smul,mul_smul_comm]

theorem coeffB_diff (H : Lift G S ∨ Central G S) (ha : 2 ≤ a)
    (r : ℕ) (m : f ∈ span a b (faceB a b j)) :
    diff G S.B r (X 3 * f) = M G (X 1 * coeffs S.B r * f) := by
  induction m using Submodule.span_induction with
  | mem f m =>
    obtain ⟨x,y,s,t,p,rfl⟩ := m
    by_cases h : s=a
    · exact diff_B_top H r p h
    unfold faceB at p
    have d : X 3 * mono x y s t ∈ span a b (rectB (a-1) b (a-1) b) := by
      rw [show (X 3 : Poly a b) = mono 0 0 0 1 by simp [mono],mono_mul]
      exact mono_mem (by unfold rectB; omega)
    rw [diff_B_inner H _ d ha,show (X 1 : Poly a b) = mono 0 1 0 0 by simp [mono],
      mul_comm _ (coeffs S.B r),mul_assoc,mono_mul]
    symm
    have k : (mono (0+x) (1+y) (0+s) (0+t) : Poly a b) ∈
        span a b (fun _ _ s t => s<a ∧ t<b) := mono_mem (by omega)
    exact free_target G (span_mul (coeffB_mem H r) k (by unfold faceB; intros; omega))
  | zero => simp [diff,sym,rev]
  | add _ _ _ _ i l => rw [mul_add,diff_add,i,l,mul_add,map_add]
  | smul _ _ _ i => rw [mul_smul_comm,diff_scale,i,mul_smul_comm,map_smul]

theorem D_permitted (H : Lift G S ∨ Central G S) (j : ℕ) :
    totalD S j ∈ span a b (permitted G S) := by
  by_cases L : Lift G S
  · exact span_mono (by
      intro x y s t p
      unfold permitted
      exact ⟨by omega,by omega,by omega,by omega,by intros; omega,fun h => (h L).elim⟩)
      (D_mem H j)
  have C := H.resolve_left L
  have z : coeffs S.B j = 0 := by simp [coeffs,C.dimB]
  rw [totalD,z,mul_zero,add_zero,show (X 1 : Poly a b) = mono 0 1 0 0 by simp [mono]]
  have m : coeffs S.A j ∈ central a b := by
    apply Submodule.sum_mem
    intro l h
    have := (mem_Ico.mp h).1
    apply nmem
    apply shift_mem (C.dimA l)
    intros; omega
  apply shift_mem m
  unfold permitted; intros; omega

theorem diff_total (H : Lift G S ∨ Central G S) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (r : ℕ) (h : f ∈ span a b (permitted G S)) :
    M G (totalX S r * sym f) =
    test G S (r+1) (f + rev f) + diff G S.B r f := by
  have p := diff_A H ha hb h r
  rw [diff,CharTwo.add_eq_zero] at p
  unfold test totalX diff
  rw [add_mul,map_add,p,mul_add xi,add_mul,map_add,add_add_add_comm,
    CharTwo.add_self_eq_zero,add_zero]

theorem correction (H : Lift G S ∨ Central G S) (ha : 2 ≤ a) (hb : 2 ≤ b) (r i : ℕ) :
    M G (totalX S r * sym (totalD S i)) =
      test G S (r+1) (totalD S i) + test G S (r+1) (rev (totalD S i)) +
      (M G (X 1 * coeffs S.B r * rev (coeffs S.A i)) +
       M G (X 1 * coeffs S.B r * coeffs S.B i)) := by
  rw [diff_total H ha hb r (D_permitted H i)]
  have k : diff G S.B r (totalD S i) = _ :=
    (diff_add G S.B r _ _).trans (congrArg₂ (· + ·)
      (coeffA_diff H ha r (coeffA_mem H i)) (coeffB_diff H ha r (coeffB_mem H i)))
  rw [k,test,mul_add,map_add]; rfl

end
end Harborth.OddGrid.Slot.First
end

/-! ### TransferCompletion -/
section
namespace Harborth.OddGrid.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {S : System a b}

def Move (_H : Lift G S ∨ Central G S) : Prop :=
  ∀ (r : ℕ) (f : Poly a b), f ∈ span a b
    (fun x y s t => x<a ∧ s<a ∧ y≤b ∧ t≤b ∧ (¬ Lift G S → y+t<2*b)) →
    M G (totalX S r * (f + rho f)) = test G S (r+1) (f + rho f)

end
end Harborth.OddGrid.Slot.First
end

/-! ### TransferCompletionRec -/
section
namespace Harborth.OddGrid.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b i j : ℕ} {G : B1 a b 1} {S : System a b} {H : Lift G S ∨ Central G S}
variable {f g : Poly a b}

theorem py_xi (k : ℕ) (f : Poly a b) : py k (xi * f) = xi * py k f := by
  induction f using by_mono with
  | h =>
    rw [show (xi : Poly a b) = mono 1 0 0 0 + mono 0 0 1 0 by simp [xi,mono]]
    simp only [add_mul,mono_mul,py,map_add,onMono_apply,zero_add]
  | z => simp
  | add _ _ i j => rw [mul_add,map_add,i,j,map_add,mul_add]
  | scale _ _ i => rw [mul_smul_comm,map_smul,i,map_smul,mul_smul_comm]

theorem py_rho (k : ℕ) (f : Poly a b) : py k (rho f) = rho (py k f) := by
  induction f using by_mono with
  | h => simp only [rho_mono,py,onMono_apply]
  | z => simp
  | add _ _ i j => simp only [map_add,i,j]
  | scale _ _ i => simp only [map_smul,i]

theorem py_y (k : ℕ) (f : Poly a b) : py k (X 1 * f) = py k (X 3 * f) := by
  have h := py_eta k f
  rw [eta,add_mul,map_add,CharTwo.add_eq_zero] at h
  exact h

theorem py_rev_y (k : ℕ) (f : Poly a b) :
    py k (X 1 * rev f) = rho (py k (X 1 * f)) := by
  rw [py_y,show X 3 * rev f = rev (X 1 * f) by simp [rev,flip],
    ← py_base k (rev _),py_rev,py_rho,py_base]

theorem totalY_step (H : Lift G S ∨ Central G S) (k i : ℕ) :
    py k (totalY S i) = py k (totalD S i) + xi * py k (totalY S (i+1)) := by
  rw [← py_xi,← map_add]
  apply CharTwo.add_eq_zero.mp
  rw [← map_add]
  let z := X 2 * (X 1 * next S.A i + X 3 * next S.B i)
  have e : totalY S i + (totalD S i + xi * totalY S (i+1)) = eta * z := by
    unfold totalY totalD z
    rw [step (stopA H) i,step (stopB H) i,shift_next (stopA H),shift_next (stopB H)]
    unfold xi theta v eta
    ring_nf
    simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]
  rw [e,py_eta]

def alt (f : Poly a b) := f + rho f
def patch (H : Lift G S ∨ Central G S) (i : ℕ) :=
  py b (X 1 * term H i) + alt (py b (totalY S i))

theorem patch_zero (H : Lift G S ∨ Central G S) : patch H 0 = 0 := by
  have m : py b (X 1 * py 0 S.J) = py b (X 1 * S.J) := by
    obtain ⟨q,hq⟩ := py_dvd S.J
    apply CharTwo.add_eq_zero.mp
    rw [add_comm,← map_add,← mul_add,hq,mul_left_comm,py_eta]
  have k : py b (totalY S 0) = py b (X 1 * S.r 0) := by
    rw [totalY,System.r,shift_zero,shift_zero,mul_add,map_add,map_add,py_y _ (S.B.r 0)]
  rw [patch,term_zero,m,k,System.J,mul_add,map_add,py_rev_y,alt,CharTwo.add_self_eq_zero]

theorem patch_step (v : Valid H i) :
    xi * patch H (i+1) = patch H i + alt (py b (totalD S i)) := by
  unfold patch alt
  rw [v.eq,mul_left_comm (X 1),py_xi,totalY_step H b i,map_add,map_mul rho,rho_xi]
  ring_nf
  simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]
  <;> ring

end
end Harborth.OddGrid.Slot.First
end

/-! ### TransferCompletionBound -/
section
namespace Harborth.OddGrid.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b i j : ℕ} {G : B1 a b 1} {S : System a b} {H : Lift G S ∨ Central G S}
variable {f g : Poly a b}

def outer (G : B1 a b 1) (S : System a b) : Pred := fun x y s t =>
  x≤a ∧ s≤a ∧ y≤b ∧ t≤b ∧ (¬ Lift G S → y<b)

def inner (G : B1 a b 1) (S : System a b) : Pred := fun x y s t =>
  x<a ∧ s<a ∧ y≤b ∧ t≤b ∧ (¬ Lift G S → y<b)

theorem d_outer (H : Lift G S ∨ Central G S) (i : ℕ) :
    py b (totalD S i) ∈ span a b (outer G S) := by
  by_cases h : Lift G S
  · apply span_map _ (D_mem H i)
    intro x y s t p
    rw [py,onMono_apply]
    apply mono_mem; unfold outer; grind
  have c := H.resolve_left h
  have k : coeffs S.A i ∈ span a b (fun x y s t => x<a ∧ y<b ∧ s<a ∧ t<b) := by
    apply Submodule.sum_mem
    intro l _
    apply nmem
    apply shift_mem (c.dimA l)
    intros; omega
  have z : coeffs S.B i = 0 := by simp [coeffs,c.dimB]
  rw [totalD,z,mul_zero,add_zero,show (X 1 : Poly a b) = mono 0 1 0 0 by simp [mono]]
  have l : (mono 0 1 0 0 : Poly a b) * coeffs S.A i ∈
      span a b (fun x y s t => x<a ∧ y≤b ∧ s<a ∧ t<b) := shift_mem k (by intros; omega)
  apply span_map _ l
  intro x y s t p
  rw [py,onMono_apply]
  apply mono_mem; unfold outer; omega

theorem outer_alt (h : f ∈ span a b (outer G S)) : alt f ∈ span a b (outer G S) := by
  refine Submodule.add_mem _ h ?_
  apply span_map rho.toLinearMap h
  intro x y s t k
  change rho (mono x y s t) ∈ _
  rw [rho_mono]
  exact mono_mem ⟨k.2.1,k.1,k.2.2⟩

theorem inner_div (h : xi * f ∈ span a b (outer G S)) : f ∈ span a b (inner G S) := by
  apply span_iff.mpr
  intro m hm
  have nz : f ≠ 0 := by rintro rfl; simp at hm
  have nx : (xi : Poly a b) ≠ 0 := left_ne_zero_of_mul wz_ne
  have k (i : Fin 4) (r : ℕ) (u : ∀ n : Fin 4 →₀ ℕ, outer G S (n 0) (n 1) (n 2) (n 3) →
      n i ≤ r) : degreeOf i (xi : Poly a b) + m i ≤ r := by
    refine le_trans (Nat.add_le_add_left
      (degreeOf_le_iff.mp (le_refl (degreeOf i f)) m hm) _) ?_
    rw [← degreeOf_mul_eq nx nz]
    exact degreeOf_le_iff.mpr fun n hn => u n (span_iff.mp h n hn)
  have dx := k 0 a (fun _ p => p.1)
  have ds := k 2 a (fun _ p => p.2.1)
  have dy := k 1 b (fun _ p => p.2.2.1)
  have dt := k 3 b (fun _ p => p.2.2.2.1)
  have one (i j : Fin 4) (hij : i ≠ j) :
      degreeOf i (X i + X j : Poly a b) = 1 := by
    have lt : degreeOf i (X j : Poly a b) < degreeOf i (X i : Poly a b) := by
      rw [degreeOf_X_of_ne hij,degreeOf_X_self]; decide
    rw [degreeOf_add_eq_of_degreeOf_lt lt,degreeOf_X_self]
  rw [xi,one 0 2 (by decide)] at dx
  rw [xi,add_comm (X 0),one 2 0 (by decide)] at ds
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  intro no
  obtain ⟨n,hn⟩ := support_nonempty.mpr (mul_ne_zero nx nz)
  have pos := (span_iff.mp h n hn).2.2.2.2 no
  have := k 1 (b-1) (fun _ p => Nat.le_sub_one_of_lt (p.2.2.2.2 no))
  omega

theorem patch_mem (v : ∀ r < i, Valid H r) : patch H i ∈ span a b (inner G S) := by
  induction i with
  | zero => rw [patch_zero]; exact Submodule.zero_mem _
  | succ i ih =>
    apply inner_div
    rw [patch_step (v i (by omega))]
    refine Submodule.add_mem _ (span_mono ?_ (ih (fun r hr => v r (by omega))))
      (outer_alt (d_outer H i))
    exact fun _ _ _ _ k => ⟨k.1.le,k.2.1.le,k.2.2⟩

end
end Harborth.OddGrid.Slot.First
end

/-! ### TransferCompletionHalf -/
section
namespace Harborth.OddGrid.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b i j : ℕ} {G : B1 a b 1} {S : System a b} {H : Lift G S ∨ Central G S}
variable {f g : Poly a b}

theorem py_bar (k : ℕ) (f : Poly a b) : py 0 (py k f) = py 0 f := by
  induction f using by_mono with
  | h x y s t =>
    simp only [py,onMono_apply]
    rw [show y+t-k+min (y+t) k=y+t by omega]
  | z => simp
  | add _ _ i j => simp only [map_add,i,j]
  | scale _ _ i => simp only [map_smul,i]

theorem lower_alt (f : Poly a b) : alt (lower (alt f)) = alt f := by
  have h : equal (rho f) = equal f := by
    induction f using by_mono with
    | h x y s t =>
      rw [rho_mono,equal,onMono_apply,onMono_apply]
      by_cases k : x=s
      · simp [k]
      · simp [k,Ne.symm k]
    | z => simp
    | add _ _ i j => simp only [map_add,i,j]
    | scale _ _ i => simp only [map_smul,i]
  have k : rho (alt f) = alt f := by rw [alt,map_add,rho_rho,add_comm]
  have z : equal (alt f) = 0 := by rw [alt,map_add,h,CharTwo.add_self_eq_zero]
  have q := split_polynomial (alt f)
  rw [k,z,add_zero] at q
  exact q.symm

def wing (H : Lift G S ∨ Central G S) (j : ℕ) :=
  mono 0 1 1 0 * term H (j+1)

theorem wing_alt (hs : rho (term H i) = term H i) (hd : px 0 (term H i) = 0) :
    alt (wing H i) = X 1 * term H i := by
  have e := term_succ H i
  rw [hd,add_zero] at e
  have k : rho (term H (i+1)) = term H (i+1) := by
    apply mul_left_cancel₀ (show (xi : Poly a b) ≠ 0 from left_ne_zero_of_mul wz_ne)
    rw [← rho_xi,← map_mul,rho_xi,← e,hs]
  rw [alt,wing,map_mul,rho_mono,k,e]
  simp [mono,xi]; ring

theorem patch_alt (hs : rho (term H i) = term H i) (hd : px 0 (term H i) = 0) :
    alt (lower (patch H i)) = patch H i := by
  have k : patch H i = alt (py b (wing H i + totalY S i)) := by
    rw [patch,← wing_alt hs hd]
    simp only [alt,map_add,py_rho]
    ac_rfl
  rw [k,lower_alt]

theorem col_read (v : Valid H i)
    (hf : f ∈ span a b (fun x y s t => x≤a ∧ y≤b ∧ s≤a ∧ t≤b)) :
    fold (col G) (term H i * f) = M G (totalX S i * alt f) := by
  unfold alt
  induction hf using Submodule.span_induction with
  | mem f m =>
    obtain ⟨x,y,s,t,k,rfl⟩ := m
    rw [mul_comm,← col_py G (mono x y s t) _,py,onMono_apply,
      Nat.sub_zero,Nat.min_zero,add_comm y,mul_comm,v.tests s k.2.2.1 x k.1 t k.2.2.2 y k.2.1,
      rho_mono,add_comm (mono _ _ _ _),mul_comm]
    rfl
  | zero => simp
  | add f g _ _ h k =>
    rw [mul_add,map_add,h,k,map_add rho,add_add_add_comm f g,← map_add,← mul_add]
  | smul c f _ h => rw [mul_smul_comm,map_smul,h,map_smul,← smul_add,mul_smul_comm,map_smul]

theorem wing_eq (v : Valid H i) (hd : px 0 (term H (i+1)) = 0) :
    fold (col G) (mono 0 1 1 0 * (term H (i+1))^2) =
      fold (col G) (term H i * wing H (i+1)) := by
  have e := term_succ H (i+1)
  rw [hd,add_zero] at e
  rw [v.eq,wing,e]
  congr 1
  ring

theorem completion (h : ∀ r ≤ j, Valid H r) (hd : px 0 (term H (j+1)) = 0) :
    fold (col G) (mono 0 1 1 0 * (term H (j+1))^2) =
      fold (col G) (term H j * totalY S (j+1)) + M G (totalX S j * patch H (j+1)) := by
  have v := h j le_rfl
  have k := patch_alt v.next_symm hd
  have m := lower_mem (patch_mem (H:=H) (i:=j+1) (fun r hr => h r (by omega)))
  let f := wing H (j+1) + (totalY S (j+1) + lower (patch H (j+1)))
  have bnd : py 0 f ∈ span a b (under a) := by
    have g : f ∈ span a b (fun x _ s _ => x+s ≤ 2*a) := by
      refine Submodule.add_mem _ (shift_mem (OddGrid.Slot.First.line H (j+1+1)).property ?_)
        (Submodule.add_mem _ (span_mono ?_ (Y_mem H (j:=j+1) (by omega))) (span_mono ?_ m))
      · unfold bounds; intros; omega
      · intros; omega
      · unfold inner; intros; omega
    apply span_map _ g
    intro x y s t p
    rw [py,onMono_apply]
    apply mono_mem; unfold under; omega
  have sym : rho (py 0 f) = py 0 f := by
    apply CharTwo.add_eq_zero.mp
    rw [← py_rho,← map_add,add_comm]
    have e : alt f = X 1 * term H (j+1) + (alt (totalY S (j+1)) + patch H (j+1)) := by
      rw [← wing_alt v.next_symm hd,← k]
      unfold f alt
      simp only [map_add]
      ac_rfl
    change py 0 (alt f) = 0
    rw [e,patch]
    simp only [alt,map_add,← py_rho,py_bar]
    rw [← add_assoc,CharTwo.add_self_eq_zero]
  have z := v.symmetric_vanish bnd sym
  rw [mul_comm,col_py,mul_comm] at z
  unfold f at z
  rw [mul_add,mul_add,map_add,map_add,col_read v (span_mono (by
    unfold inner; intros; omega) m),k] at z
  rw [wing_eq v hd]
  exact CharTwo.add_eq_zero.mp z

end
end Harborth.OddGrid.Slot.First
end

/-! ### TransferCompletionTest -/
section
namespace Harborth.OddGrid.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b i j : ℕ} {G : B1 a b 1} {S : System a b} {H : Lift G S ∨ Central G S}
variable {f g : Poly a b}

def full (a b : ℕ) : Pred := fun x y s t => x≤a ∧ y≤b ∧ s≤a ∧ t≤b

theorem full_alt (m : f ∈ span a b (full a b)) : alt f ∈ span a b (full a b) := by
  refine Submodule.add_mem _ m ?_
  apply span_map rho.toLinearMap m
  intro x y s t h
  change rho (mono x y s t) ∈ _
  rw [rho_mono]; exact mono_mem ⟨h.2.2.1,h.2.1,h.1,h.2.2.2⟩

theorem split_dvd (f : Poly a b) : wz ∣ alt (py b f) + alt f := by
  have h : px (a-1) (alt (py b f) + alt f) = 0 := by
    rw [← px_base]
    simp only [alt,map_add,px_rho,CharTwo.add_self_eq_zero,map_zero]
  have k : py (b-1) (alt (py b f) + alt f) = 0 := by
    rw [← py_base]
    simp only [alt,map_add,py_rho,py_bar,CharTwo.add_self_eq_zero,map_zero]
  have z := divisible (alt (py b f) + alt f)
  rwa [low,h,k,map_zero,add_zero,add_zero,add_zero] at z

theorem total_free (H : Lift G S ∨ Central G S) (r : ℕ)
    (m : f ∈ span a b (full a b)) (hd : wz ∣ f) : M G (totalX S r * f) = 0 := by
  obtain ⟨q,rfl⟩ := hd
  have e : q ∈ central a b := by
    apply span_iff.mpr
    intro n hn
    exact ⟨quotient_bound m n hn 0 a (fun _ u => u.1),
      quotient_bound m n hn 1 b (fun _ u => u.2.1),
      quotient_bound m n hn 2 a (fun _ u => u.2.2.1),
      quotient_bound m n hn 3 b (fun _ u => u.2.2.2)⟩
  have k (l : ℕ) : M G (mono (l-r) l 0 0 * S.r l * (wz*q)) = 0 := by
    rw [show mono (l-r) l 0 0 * S.r l * (wz*q) =
      wz * S.r l * (mono (l-r) l 0 0 * q) by ac_rfl]
    apply basic H
    apply shift_mem e
    unfold ordinary; intros; omega
  by_cases z : r = 0
  · simpa [z,totalX,mono,System.r] using k 0
  simp only [totalX,shift,if_neg z,← sum_add_distrib,← nsmul_add,← mul_add,sum_mul,
    map_sum,smul_mul_assoc,map_nsmul]
  refine sum_eq_zero fun l _ => ?_
  rw [← System.r,k,nsmul_zero]

theorem split_read (H : Lift G S ∨ Central G S) (r i : ℕ) :
    M G (totalX S r * alt (py b (totalD S i))) = M G (totalX S r * alt (totalD S i)) := by
  apply CharTwo.add_eq_zero.mp
  rw [← map_add,← mul_add]
  apply total_free H _ _ (split_dvd _)
  exact Submodule.add_mem _ (full_alt (span_mono (by unfold outer full; intros; omega)
    (d_outer H i))) (full_alt (span_mono (by unfold full; intros; omega) (D_mem H i)))

theorem patch_move (m : Move H) (h : ∀ k < i, Valid H k)
    (hs : rho (term H i) = term H i) (hd : px 0 (term H i) = 0) (r : ℕ) :
    M G (totalX S r * patch H i) = M G (xi * totalX S (r+1) * patch H i) := by
  have k := m r _ (span_mono (by
    intro x y s t e
    unfold inner at e
    exact ⟨e.1,e.2.1,e.2.2.1,e.2.2.2.1,fun no => by
      have := e.2.2.2.2 no; omega⟩)
    (lower_mem (patch_mem (H:=H) (i:=i) h)))
  rw [← alt,patch_alt hs hd] at k
  exact k

end
end Harborth.OddGrid.Slot.First
end

/-! ### TransferCompletionSeries -/
section
namespace Harborth.OddGrid.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b i j : ℕ} {G : B1 a b 1} {S : System a b} {H : Lift G S ∨ Central G S}
variable {f g : Poly a b}

def coeffTest (G : B1 a b 1) (S : System a b) (r i : ℕ) :=
  M G (totalX S r * alt (totalD S i))

theorem patch_series (m : Move H) (h : ∀ k < i, Valid H k)
    (hs : rho (term H i) = term H i) (hd : px 0 (term H i) = 0) (r : ℕ) :
    M G (totalX S r * patch H i) =
      ∑ l ∈ range i, coeffTest G S (r+1+l) (i-(l+1)) := by
  induction i generalizing r with
  | zero => simp [patch_zero]
  | succ i ih =>
    have v := h i (by omega)
    rw [patch_move m h hs hd,mul_comm xi,mul_assoc,patch_step v,mul_add,map_add,
      split_read H,ih (fun k hk => h k (by omega)) v.symm v.diag (r+1),sum_range_succ',
      Nat.add_zero,Nat.add_sub_cancel,show M G (totalX S (r+1) * alt (totalD S i)) =
        coeffTest G S (r+1) i by rfl]
    refine congrArg (fun z : K a b => z + coeffTest G S (r+1) i) ?_
    refine sum_congr rfl fun l _ => ?_
    rw [show r+1+1+l = r+1+(l+1) by omega,show i+1-(l+1+1)=i-(l+1) by omega]

theorem column_step (v : Valid H i) (k : ℕ) :
    fold (col G) (term H i * totalY S k) =
      fold (col G) (term H i * (xi * totalY S (k+1))) + coeffTest G S i k := by
  have m : totalD S k ∈ span a b (fun x y s t => x≤a ∧ y≤b ∧ s≤a ∧ t≤b) :=
    span_mono (by intros; omega) (D_mem H _)
  rw [mul_comm,← col_py G (totalY S k),totalY_step H 0,← py_xi,add_mul,map_add,col_py,col_py,
    mul_comm (totalD S _),col_read v m,add_comm,mul_comm (xi * _)]
  rfl

theorem column_series (h : ∀ r ≤ j, Valid H r) (k : ℕ) :
    fold (col G) (term H j * totalY S k) =
      fold (col G) (S.J * (xi * totalY S (k+(j+1)))) +
        ∑ r ∈ range (j+1), coeffTest G S r (k+(j+1)-(r+1)) := by
  induction j generalizing k with
  | zero =>
    rw [column_step (h 0 le_rfl),term_zero,col_py,sum_range_one,Nat.add_sub_cancel]
  | succ j ih =>
    have v := h j (by omega)
    rw [column_step (h _ le_rfl),← mul_assoc,mul_comm (term H _),← v.eq,
      ih (fun r hr => h r (by omega)) (k+1),sum_range_succ _ (j+1),add_assoc (fold (col G) _),
      show k+1+(j+1)=k+(j+1+1) by omega,Nat.add_sub_cancel]

theorem expansion (P : Prepared G S) (m : Move P.kind) (j : ℕ)
    (h : ∀ r ≤ j, Valid P.kind r) (hd : px 0 (term P.kind (j+1)) = 0) :
    fold (col G) (mono 0 1 1 0 * (term P.kind (j+1))^2) =
      fold (col G) (S.J * (xi * totalY S (2*(j+1)))) +
        ∑ r ∈ range (2*(j+1)), M G (totalX S r *
          (totalD S (2*(j+1)-(r+1)) + rho (totalD S (2*(j+1)-(r+1))))) := by
  rw [completion h hd,column_series h,patch_series m (fun r hr => h r (by omega))
    (h j le_rfl).next_symm hd,two_mul,sum_range_add _ (j+1) (j+1),add_assoc]
  refine congrArg₂ (· + ·) rfl (congrArg₂ (· + ·) rfl ?_)
  refine sum_congr rfl fun r _ => ?_
  rw [show j+1+(j+1)-(j+1+r+1)=j+1-(r+1) by omega]
  rfl

end
end Harborth.OddGrid.Slot.First
end

/-! ### TransferBack -/
section
namespace Harborth.OddGrid.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b i p q : ℕ} {G : B1 a b 1} {S : System a b} {T : Tail a b}

def back (S : System a b) (i : ℕ) := rev (shift S.A (i+1)) + X 1 * rev (next S.B i)

def admissible (a b p q : ℕ) : Pred := fun x y s t =>
  ∃ d, x < a+d ∧ y < b+d+q ∧ s+d < a ∧ t+d < b+p ∧ t < b

/-- Common form for A, B and the central case. -/
theorem back_test {f : Poly a b}
    (dim : ∀ l, T.e l ∈ span a b (fun _ _ s t => s < a+p ∧ t < b+q))
    (pq : p+q ≤ 1)
    (van : ∀ l E, E ∈ span a b (fun x y s t =>
      x < a+l ∧ y < b+l+q ∧ s < a ∧ t < b+p ∧ (l=0 → t<b)) →
      M G (wz * T.r l * E) = 0)
    (hf : f ∈ span a b (admissible a b p q)) (r : ℕ) :
    M G (wz * shift T r * f) = 0 := by
  have tail (l g h : ℕ) (hg : g ≤ l) (hh : h ≤ l) :
      M G (wz * (mono g h 0 0 * T.r l) * f) = 0 := by
    apply span_test hf
    rintro x y s t ⟨d,hx,hy,hs,ht,ht'⟩
    rw [show wz * (mono g h 0 0 * T.r l) * mono x y s t =
      wz * T.r l * (mono g h 0 0 * mono x y s t) by ac_rfl,mono_mul,zero_add,zero_add]
    suffices ∀ j ≤ d, M G (wz * T.r (l+j) * mono (g+x) (h+y) (j+s) (j+t)) = 0 by
      simpa using this 0 (Nat.zero_le _)
    intro j hj
    induction hj using Nat.decreasingInduction with
    | self =>
      apply van
      apply mono_mem
      omega
    | of_succ j hj ih =>
      have k : M G (wz * T.e (l+j) * mono (g+x) (h+y) (j+s) (j+t)) = 0 := by
        rw [mul_assoc,mul_comm (T.e _)]
        apply pre_free
        apply shift_mem (dim _)
        intros; omega
      rw [T.recurs (l+j),mul_add,add_mul,map_add,k,zero_add]
      convert ih using 2
      simp only [mono,v,pow_add,pow_one,Nat.add_assoc]; ring
  by_cases z : r = 0
  · subst r
    simpa [mono] using tail 0 0 0 le_rfl le_rfl
  simp only [shift,if_neg z,mul_sum,sum_mul,map_sum,mul_smul_comm,smul_mul_assoc,map_nsmul]
  apply sum_eq_zero
  intro l _
  rw [tail l (l-r) l (Nat.sub_le _ _) le_rfl,nsmul_zero]

theorem next_mem {P : ℕ → Pred} {Q : Pred} (dim : ∀ l, T.e l ∈ span a b (P l))
    (i : ℕ) (k : ∀ l, i ≤ l → ∀ d x y s t, P (l+1+d) x y s t →
      Q (s+d) (t+d) (l-i+x) (l+y)) : rev (next T i) ∈ span a b Q := by
  unfold next rev
  rw [map_sum]
  apply Submodule.sum_mem
  intro l hl
  rw [map_nsmul]
  apply nmem
  have il := (mem_Ico.mp hl).1
  suffices ∀ d, rev (mono (l-i) l 0 0 * (v^d * T.r (l+1+d))) ∈ span a b Q by
    simpa only [pow_zero,one_mul,Nat.add_zero,rev] using this 0
  intro d
  obtain ⟨N,H⟩ := T.finite
  suffices ∀ j d, N ≤ l+1+d+j →
      rev (mono (l-i) l 0 0 * (v^d * T.r (l+1+d))) ∈ span a b Q from this N d (by omega)
  intro j
  induction j with
  | zero =>
    intro d hd
    simp [H _ (by omega : N ≤ l+1+d),rev]
  | succ j ih =>
    intro d hd
    rw [T.recurs (l+1+d),mul_add,← mul_assoc (v^d),← pow_succ,mul_add,rev,map_add]
    refine Submodule.add_mem _ ?_ (ih (d+1) (by omega))
    have m := dim (l+1+d)
    rw [v_pow]
    generalize T.e (l+1+d) = f at m ⊢
    induction m using Submodule.span_induction with
    | mem f m =>
      obtain ⟨x,y,s,t,z,rfl⟩ := m
      rw [mono_mul,mono_mul,← rev,rev_mono]
      simp only [zero_add,add_comm d]
      exact mono_mem (k l il d _ _ _ _ z)
    | zero => simp
    | add _ _ _ _ i j => simp only [mul_add,map_add]; exact Submodule.add_mem _ i j
    | smul c _ _ i =>
      simp only [mul_smul_comm,map_smul]
      exact Submodule.smul_mem _ c i

theorem back_mem (h : Lift G S) (i : ℕ) (k : (p=0 ∧ q=1) ∨ (p=1 ∧ q=0)) :
    back S i ∈ span a b (admissible a b p q) := by
  rw [back,shift_next (stopA (.inl h)) i,rev,map_mul,rename_X,
    show flip 1 = 3 from rfl,← rev,
    show (X 3 : Poly a b) = mono 0 0 0 1 by simp [mono],
    show (X 1 : Poly a b) = mono 0 1 0 0 by simp [mono]]
  refine Submodule.add_mem _ ?_ ?_
  · apply shift_mem (P:=fun x y s t => admissible a b p q x y s (1+t)) _ (by simp)
    apply next_mem h.dimA
    intro l hl d x y s t e
    unfold shapeA at e
    by_cases z : q=1 ∨ t<b
    · exact ⟨d,by omega⟩
    · exact ⟨d+1,by omega⟩
  · apply shift_mem (P:=fun x y s t => admissible a b p q x (1+y) s t) _ (by simp)
    apply next_mem h.dimB
    intro l hl d x y s t e
    unfold shapeB at e
    by_cases z : q=1 ∧ s<a
    · exact ⟨d,by omega⟩
    · exact ⟨d+1,by omega⟩

theorem back_central (h : Central G S) (i : ℕ) :
    back S i ∈ span a b (admissible a b 0 0) := by
  have z : next S.B i = 0 := by simp [next,zero_tail S.B h.dimB]
  rw [back,shift_next (stopA (.inr h)) i,z,rev,map_mul,rename_X,
    show flip 1 = 3 from rfl,← rev,show rev (0 : Poly a b) = 0 by simp [rev],mul_zero,add_zero,
    show (X 3 : Poly a b) = mono 0 0 0 1 by simp [mono]]
  apply shift_mem (P:=fun x y s t => admissible a b 0 0 x y s (1+t)) _ (by simp)
  apply next_mem h.dimA
  intro l hl d x y s t e
  exact ⟨d,by omega⟩

theorem back_zero (H : Lift G S ∨ Central G S) (r i : ℕ) :
    M G (wz * totalX S r * back S i) = 0 := by
  rw [totalX,mul_add,add_mul,map_add]
  rcases H with h|h
  · have m := back_test (T:=S.A) (G:=G) (p:=0) (q:=1)
      (fun l => span_mono (by unfold shapeA; intros; omega) (h.dimA l))
      (by decide) (fun l E k => h.vanA l E (span_mono (by unfold testA; intros; omega) k))
      (back_mem h i (.inl ⟨rfl,rfl⟩)) r
    have n := back_test (T:=S.B) (G:=G) (p:=1) (q:=0)
      (fun l => span_mono (by unfold shapeB; intros; omega) (h.dimB l))
      (by decide) (fun l E k => h.vanB l E (span_mono (by unfold testB; intros; omega) k))
      (back_mem h i (.inr ⟨rfl,rfl⟩)) r
    rw [m,n,add_zero]
  · have m := back_test (T:=S.A) (G:=G) (p:=0) (q:=0)
      (fun l => span_mono (by intros; omega) (h.dimA l))
      (by decide) (fun l E k => h.vanA l E (span_mono (by intros; omega) k))
      (back_central h i) r
    rw [m]
    simp [shift,zero_tail S.B h.dimB]

end
end Harborth.OddGrid.Slot.First
end

/-! ### TransferCorner -/
section
namespace Harborth.OddGrid.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {S : System a b}

def target (a b : ℕ) : Pred := fun _ _ s t => s<a ∧ t<b

theorem backA (H : Lift G S ∨ Central G S) (i : ℕ) :
    X 3 * rev (next S.A i) ∈ span a b (target a b) := by
  rw [show (X 3 : Poly a b) = mono 0 0 0 1 by simp [mono]]
  apply shift_mem (P:=fun _ _ s t => s<a ∧ 1+t<b) _ (by unfold target; simp)
  apply next_mem (A_mem H)
  unfold shapeA; intros; omega

theorem backB (H : Lift G S ∨ Central G S) (i : ℕ) :
    X 1 * rev (next S.B i) ∈ span a b (fun _ _ s t => s+1<a ∧ t<b) := by
  rw [show (X 1 : Poly a b) = mono 0 1 0 0 by simp [mono]]
  apply shift_mem (P:=fun _ _ s t => s+1<a ∧ t<b) _ (by simp)
  apply next_mem (B_mem H)
  unfold shapeB; intros; omega

theorem back_eq (H : Lift G S ∨ Central G S) (i : ℕ) :
    back S i = X 3 * rev (next S.A i) + X 1 * rev (next S.B i) := by
  rw [back,shift_next (stopA H),rev,map_mul,rename_X]; rfl

theorem shiftA_bound (H : Lift G S ∨ Central G S) (i : ℕ) :
    rev (shift S.A i) ∈ span a b (target a b) := by
  cases i with
  | zero =>
    rw [shift_zero]
    apply span_rev (P:=fun x y _ _ => x<a ∧ y<b) _ (by unfold target; simp)
    suffices ∀ j, S.A.r j ∈ span a b (fun x y _ _ => x<a ∧ y<b) from this 0
    intro j
    induction j using tail_ind S.A with
    | z j h => rw [h]; exact Submodule.zero_mem _
    | step j ih =>
      rw [S.A.recurs j,show (v : Poly a b) = mono 0 0 1 1 by simp [v,mono]]
      exact Submodule.add_mem _ (span_mono (by unfold shapeA; intros; omega) (A_mem H j))
        (shift_mem ih (by intros; omega))
  | succ i =>
    rw [shift_next (stopA H),rev,map_mul,rename_X]
    exact backA H i

theorem corner_bound (H : Lift G S ∨ Central G S) (i : ℕ) :
    X 2 * back S i + rev (coeffs S.A i) ∈ span a b (target a b) := by
  have h : X 2 * back S i + rev (coeffs S.A i) =
      rev (shift S.A i) + (X 0 * X 1 * rev (next S.A i)) + X 2 * (X 1 * rev (next S.B i)) := by
    rw [back_eq H,step (stopA H) i]
    simp only [rev,theta,v,map_add,map_mul,rename_X,show flip 0=2 from rfl,show flip 1=3 from rfl,
      show flip 2=0 from rfl,show flip 3=1 from rfl]
    ring_nf
    simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]
  rw [h,show (X 0 * X 1 : Poly a b) = mono 1 1 0 0 by simp [mono],
    show (X 2 : Poly a b) = mono 0 0 1 0 by simp [mono]]
  refine Submodule.add_mem _ (Submodule.add_mem _ (shiftA_bound H i) ?_)
    (shift_mem (backB H i) (by unfold target; intros; omega))
  apply shift_mem (P:=target a b) _ (by unfold target; simp)
  apply next_mem (A_mem H)
  unfold shapeA target; intros; omega

theorem back_corner (H : Lift G S ∨ Central G S) (r i : ℕ) :
    M G (xi * X 1 * totalC S r * back S i) =
      M G (X 1 * coeffs S.B r * rev (coeffs S.A i)) := by
  have h : back S i ∈ span a b (target a b) := by
    rw [back_eq H]
    exact Submodule.add_mem _ (backA H i)
      (span_mono (by unfold target; intros; omega) (backB H i))
  have m : xi * coeffs S.A r + X 0 * coeffs S.B r ∈
      span a b (fun _ _ s t => s ≤ a ∧ t ≤ b) := by
    rw [show (X 0 : Poly a b) = mono 1 0 0 0 by simp [mono]]
    exact Submodule.add_mem _ (span_mul xi_mem (coeffA_mem H r)
      (by unfold faceA; intros; omega)) (shift_mem (coeffB_mem H r)
        (by unfold faceB; intros; omega))
  apply CharTwo.add_eq_zero.mp
  rw [← map_add]
  have e : xi * X 1 * totalC S r * back S i + X 1 * coeffs S.B r * rev (coeffs S.A i) =
      X 1 * ((xi * coeffs S.A r + X 0 * coeffs S.B r) * back S i +
        coeffs S.B r * (X 2 * back S i + rev (coeffs S.A i))) := by
    unfold totalC xi; ring
  rw [e,show (X 1 : Poly a b) = mono 0 1 0 0 by simp [mono]]
  apply free_target
  apply shift_mem (P:=fun _ _ s t => s<2*a ∧ t<2*b) _ (by intros; omega)
  exact Submodule.add_mem _ (span_mul m h (by unfold target; intros; omega))
    (span_mul (coeffB_mem H r) (corner_bound H i) (by unfold faceB target; intros; omega))

end
end Harborth.OddGrid.Slot.First
end

/-! ### TransferTelescoping -/
section
namespace Harborth.OddGrid.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b : ℕ} {G : B1 a b 1} {S : System a b}

theorem rev_d (H : Lift G S ∨ Central G S) (i : ℕ) :
    rev (totalY S i) = rev (totalD S i) + theta * back S i := by
  rw [back_eq H,totalY,totalD,step (stopA H) i,step (stopB H) i]
  simp only [rev,theta,v,map_add,map_mul,rename_X,show flip 0=2 from rfl,show flip 1=3 from rfl,
    show flip 2=0 from rfl,show flip 3=1 from rfl]
  ring

theorem rev_y (H : Lift G S ∨ Central G S) (i : ℕ) :
    rev (totalY S (i+1)) = X 3 * back S i := by
  rw [back_eq H,totalY,shift_next (stopA H) i,shift_next (stopB H) i]
  simp only [rev,map_add,map_mul,rename_X,show flip 1=3 from rfl,show flip 3=1 from rfl]
  ring

theorem theta_x (H : Lift G S ∨ Central G S) (r : ℕ) :
    theta * totalX S (r+1) = X 1 * (totalX S r + totalC S r) := by
  unfold totalX totalC
  rw [shift_next (stopA H) r,shift_next (stopB H) r,step (stopA H) r,step (stopB H) r]
  ring_nf
  simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]

theorem reflected_term (H : Lift G S ∨ Central G S) (r i : ℕ) :
    test G S (r+1) (rev (totalD S i)) =
      test G S (r+1) (rev (totalY S i)) + test G S r (rev (totalY S (i+1))) +
      M G (X 1 * coeffs S.B r * rev (coeffs S.A i)) := by
  rw [← back_corner H,← add_zero (_ + _ + _),← back_zero H r i]
  unfold test
  rw [← map_add,← map_add,← map_add,rev_y H,rev_d H,mul_add,
    show xi * totalX S (r+1) * (theta * back S i) =
      xi * (theta * totalX S (r+1)) * back S i by ac_rfl,theta_x H]
  congr 1
  unfold xi wz
  ring_nf
  simp [show (2 : Poly a b) = 0 from CharTwo.two_eq_zero]

theorem telescope {Z : Type} [CommRing Z] [CharP Z 2] (f : ℕ → Z) (n : ℕ) :
    ∑ r ∈ range n, (f (r+1) + f r) = f n + f 0 := by
  induction n with
  | zero => simp [CharTwo.add_self_eq_zero]
  | succ n ih =>
    rw [sum_range_succ,ih,add_add_add_comm,add_comm (f 0),add_add_add_comm,
      CharTwo.add_self_eq_zero,zero_add]

theorem reflected (H : Lift G S ∨ Central G S) (j : ℕ) :
    ∑ r ∈ range (2*j), test G S (r+1) (rev (totalD S (2*j-(r+1)))) =
      test G S (2*j) (rev (totalY S 0)) + test G S 0 (rev (totalY S (2*j))) +
      ∑ r ∈ range (2*j), M G (X 1 * coeffs S.B r * rev (coeffs S.A (2*j-(r+1)))) := by
  simp only [reflected_term H]
  rw [sum_add_distrib]
  congr 1
  have eq := telescope (fun r => test G S r (rev (totalY S (2*j-r)))) (2*j)
  rw [Nat.sub_self,Nat.sub_zero] at eq
  rw [← eq]
  refine sum_congr rfl fun r hr => ?_
  have := mem_range.mp hr
  rw [show 2*j-(r+1)+1=2*j-r by omega]

end
end Harborth.OddGrid.Slot.First
end
