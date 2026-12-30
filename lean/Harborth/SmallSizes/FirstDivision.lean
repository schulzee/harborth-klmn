import Harborth.OddGrid.Final

/-!
# Small sizes: the first division for an odd grid with half-sizes at least one
The estimates of the first division of Section `sec:oddfirst` with positive half-sizes in the place
of half-sizes at least two. Paper: Section `sec:small`, Proposition `prop:oddfirst`.
-/

namespace Harborth.OddGrid.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b r j m n u v' : ℕ} {G : B1 a b 1} {S : System a b}
variable {f g : Poly a b}

set_option maxHeartbeats 900000 in
theorem diff_A_onePos (H : Lift G S ∨ Central G S) (ha : 1 ≤ a) (hb : 1 ≤ b)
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

theorem diff_APos (H : Lift G S ∨ Central G S) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (k : f ∈ span a b (permitted G S)) (r : ℕ) : diff G S.A r f = 0 := by
  induction k using Submodule.span_induction with
  | mem f m => obtain ⟨_,_,_,_,p,rfl⟩ := m; exact diff_A_onePos H ha hb p r
  | zero => simp [diff,sym,rev]
  | add _ _ _ _ i l => rw [diff_add,i,l,add_zero]
  | smul _ _ _ i => rw [diff_scale,i,smul_zero]

end
end Harborth.OddGrid.Slot.First

namespace Harborth.OddGrid.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b r j m n u v' : ℕ} {G : B1 a b 1} {S : System a b}
variable {f g : Poly a b}

set_option maxHeartbeats 900000 in

theorem diff_B_innerPos (H : Lift G S ∨ Central G S) (r : ℕ)
    (d : f ∈ span a b (rectB (a-1) b (a-1) b)) (ha : 1 ≤ a) :
    diff G S.B r f = 0 := by
  have z : M G (coeffs S.B r * sym f) = 0 :=
    free_target G (span_mul (coeffB_mem H r) (sym_mem d) (by unfold faceB rectB; intros; omega))
  have q : M G (next S.B r * residue f f) = 0 := by
    rcases H with h|h
    · exact test_next h.vanB (residue_mem d d le_rfl (by omega)) (residue_dvd rfl)
        (by unfold testB; intros; omega)
    · simp [next,zero_tail S.B h.dimB]
  rw [diff,eval_step (stopB H),q,z,add_zero]

end
end Harborth.OddGrid.Slot.First

namespace Harborth.OddGrid.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b r j m n u v' : ℕ} {G : B1 a b 1} {S : System a b}
variable {f g : Poly a b}

theorem coeffA_diffPos (H : Lift G S ∨ Central G S) (ha : 1 ≤ a)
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
    rw [diff_B_innerPos H _ d ha,rev_mono,show (X 1 : Poly a b) = mono 0 1 0 0 by simp [mono],
      mul_comm _ (coeffs S.B r),mul_assoc,mono_mul]
    symm
    have k : (mono (0+s) (1+t) (0+x) (0+y) : Poly a b) ∈
        span a b (fun _ _ s t => s<a ∧ t<b) := mono_mem (by omega)
    exact free_target G (span_mul (coeffB_mem H r) k (by unfold faceB; intros; omega))
  | zero => simp [diff,sym,rev]
  | add _ _ _ _ i l => rw [mul_add,diff_add,i,l]; simp only [rev,map_add,mul_add]
  | smul _ _ _ i => rw [mul_smul_comm,diff_scale,i]; simp only [rev,map_smul,mul_smul_comm]

theorem coeffB_diffPos (H : Lift G S ∨ Central G S) (ha : 1 ≤ a)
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
    rw [diff_B_innerPos H _ d ha,show (X 1 : Poly a b) = mono 0 1 0 0 by simp [mono],
      mul_comm _ (coeffs S.B r),mul_assoc,mono_mul]
    symm
    have k : (mono (0+x) (1+y) (0+s) (0+t) : Poly a b) ∈
        span a b (fun _ _ s t => s<a ∧ t<b) := mono_mem (by omega)
    exact free_target G (span_mul (coeffB_mem H r) k (by unfold faceB; intros; omega))
  | zero => simp [diff,sym,rev]
  | add _ _ _ _ i l => rw [mul_add,diff_add,i,l,mul_add,map_add]
  | smul _ _ _ i => rw [mul_smul_comm,diff_scale,i,mul_smul_comm,map_smul]

theorem diff_totalPos (H : Lift G S ∨ Central G S) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (r : ℕ) (h : f ∈ span a b (permitted G S)) :
    M G (totalX S r * sym f) =
    test G S (r+1) (f + rev f) + diff G S.B r f := by
  have p := diff_APos H ha hb h r
  rw [diff,CharTwo.add_eq_zero] at p
  unfold test totalX diff
  rw [add_mul,map_add,p,mul_add xi,add_mul,map_add,add_add_add_comm,
    CharTwo.add_self_eq_zero,add_zero]

theorem correctionPos (H : Lift G S ∨ Central G S) (ha : 1 ≤ a) (hb : 1 ≤ b) (r i : ℕ) :
    M G (totalX S r * sym (totalD S i)) =
      test G S (r+1) (totalD S i) + test G S (r+1) (rev (totalD S i)) +
      (M G (X 1 * coeffs S.B r * rev (coeffs S.A i)) +
       M G (X 1 * coeffs S.B r * coeffs S.B i)) := by
  rw [diff_totalPos H ha hb r (D_permitted H i)]
  have k : diff G S.B r (totalD S i) = _ :=
    (diff_add G S.B r _ _).trans (congrArg₂ (· + ·)
      (coeffA_diffPos H ha r (coeffA_mem H i)) (coeffB_diffPos H ha r (coeffB_mem H i)))
  rw [k,test,mul_add,map_add]; rfl

end
end Harborth.OddGrid.Slot.First

namespace Harborth.OddGrid.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b r j m n u v' : ℕ} {G : B1 a b 1} {S : System a b}
variable {f g : Poly a b}

theorem movePos (ha : 1 ≤ a) (hb : 1 ≤ b) (H : Lift G S ∨ Central G S) : Move H := by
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
  rw [← sym,diff_totalPos H ha hb _ k,diff_B_innerPos H _ d ha,add_zero,test,test,sym]
  apply CharTwo.add_eq_zero.mp
  rw [← map_add,← mul_add,add_add_add_comm,CharTwo.add_self_eq_zero,zero_add,add_comm (rev f)]
  rw [mul_comm xi,mul_assoc]
  exact e

theorem squaresPos (ha : 1 ≤ a) (hb : 1 ≤ b) (P : Prepared G S) : Squares P.kind := by
  intro j h hd
  have c (i : ℕ) :
      ∑ r ∈ range (2*i), M G (X 1 * coeffs S.B r * coeffs S.B (2*i-(r+1))) = 0 := by
    apply mirror
    intro p q e
    rw [show 2*i-(p+1)=q by omega,show 2*i-(q+1)=p by omega]
    congr 1
    ac_rfl
  rw [First.Square,expansion P (movePos ha hb P.kind) j h hd,First.mask P (by omega)]
  have corr := correctionPos P.kind ha hb
  unfold sym at corr
  simp only [corr,sum_add_distrib]
  rw [First.direct P.kind (by omega),First.reflected P.kind,c,cancel]

end
end Harborth.OddGrid.Slot.First
