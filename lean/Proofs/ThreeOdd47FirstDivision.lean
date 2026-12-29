import ThreeOdd47FirstExchange

/-! R96 §8. Controlled division by x+s, and the restriction t=y. -/
namespace Harborth.ThreeOdd47.Slot.First
open MvPolynomial Finset Transfer
noncomputable section
variable {a b j : ℕ} {G : B1 a b 1} {S : System a b} {f : Poly a b}

def rho : Poly a b →ₐ[K a b] Poly a b := rename ![2,1,0,3]

theorem rho_mono (x y s t : ℕ) :
    rho (mono x y s t : Poly a b) = mono s y x t := by
  simp [rho,mono,rename_X]; ac_rfl

theorem rho_rho (f : Poly a b) : rho (rho f) = f := by
  induction f using by_mono with
  | h => rw [rho_mono,rho_mono]
  | z => simp
  | add _ _ i j => simp only [map_add,i,j]
  | scale _ _ i => simp only [map_smul,i]

theorem rho_xi : rho (xi : Poly a b) = xi := by simp [rho,xi,rename_X,add_comm]

theorem py_rev (f : Poly a b) : py 0 (rev f) = rho (py 0 f) := by
  induction f using by_mono with
  | h => rw [rev_mono]; simp [py,onMono_apply,rho_mono,add_comm]
  | z => simp [rev]
  | add _ _ i j => simp only [rev,map_add] at *; rw [i,j]
  | scale _ _ i => simp only [rev,map_smul] at *; rw [i]

theorem px_rho (f : Poly a b) : px 0 (rho f) = px 0 f := by
  induction f using by_mono with
  | h => rw [rho_mono]; simp [px,onMono_apply,add_comm]
  | z => simp
  | add _ _ i j => simp only [map_add,i,j]
  | scale _ _ i => simp only [map_smul,i]

theorem py_dvd (f : Poly a b) : eta ∣ f + py 0 f := by
  induction f using by_mono with
  | h x y s t =>
    have h := dvd_mul_of_dvd_right (factor (X 1 : Poly a b) (X 3) y t 0) (X 0^x * X 2^s)
    rw [py,onMono_apply]
    unfold eta mono
    convert h using 1
    ring
  | z => simp
  | add _ _ i j => rw [map_add,add_add_add_comm]; exact dvd_add i j
  | scale _ _ i =>
    rw [map_smul,← smul_add,smul_eq_C_mul]
    exact dvd_mul_of_dvd_right i _

theorem col_py (G : B1 a b 1) (f g : Poly a b) :
    fold (col G) (py 0 f * g) = fold (col G) (f * g) := by
  obtain ⟨u,hu⟩ := py_dvd f
  apply CharTwo.add_eq_zero.mp
  rw [add_comm,← map_add,← add_mul,hu,fold_apply]
  refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
  unfold col
  split
  · next h => simp [atPair,eta,h.1,CharTwo.add_self_eq_zero]
  · simp

def bounds (a b j : ℕ) : Pred := fun x y s t =>
  x+s+j < 2*a ∧ y < 2*b ∧ t = 0

theorem initial_bound (H : Lift G S ∨ Central G S) :
    py 0 S.J ∈ span a b (bounds a b 0) := by
  have m := r_mem H 0
  have n : S.J ∈ span a b (fun x y s t => x+s < 2*a ∧ y+t < 2*b) :=
    Submodule.add_mem _ (span_mono (by unfold shape; intros; omega) m)
      (span_rev m (by unfold shape; intros; omega))
  apply span_map (py 0) n
  intro x y s t h
  rw [py,onMono_apply]; apply mono_mem; unfold bounds; omega

theorem divide_bound (hf : f ∈ span a b (bounds a b j)) :
    ∃ g ∈ span a b (bounds a b (j+1)), f + px 0 f = xi*g := by
  induction hf using Submodule.span_induction with
  | mem f m =>
    obtain ⟨x,y,s,t,h,rfl⟩ := m
    rw [px,onMono_apply]
    simp only [Nat.sub_zero,Nat.min_zero]
    unfold bounds at h
    induction s generalizing x with
    | zero => exact ⟨0,Submodule.zero_mem _,by rw [Nat.add_zero,CharTwo.add_self_eq_zero,mul_zero]⟩
    | succ s ih =>
      obtain ⟨g,m,q⟩ := ih (x+1) (by omega)
      refine ⟨mono x y s t + g,Submodule.add_mem _ (mono_mem (by unfold bounds; omega)) m,?_⟩
      rw [mul_add,← q,show x+1+s=x+(s+1) by omega,
        show xi * (mono x y s t : Poly a b) = mono x y (s+1) t + mono (x+1) y s t by
          simp only [xi,mono,pow_succ]; ring]
      rw [add_assoc,← add_assoc (mono (x+1) y s t),CharTwo.add_self_eq_zero,zero_add]
  | zero => exact ⟨0,Submodule.zero_mem _,by simp⟩
  | add _ _ _ _ i k =>
    obtain ⟨u,m,h⟩ := i
    obtain ⟨v,n,l⟩ := k
    exact ⟨u+v,Submodule.add_mem _ m n,by rw [map_add,add_add_add_comm,h,l,mul_add]⟩
  | smul c _ _ i =>
    obtain ⟨u,m,h⟩ := i
    exact ⟨c • u,Submodule.smul_mem _ c m,by rw [map_smul,← smul_add,h,mul_smul_comm]⟩

#print axioms divide_bound
#print axioms initial_bound
#print axioms py_dvd
end
end Harborth.ThreeOdd47.Slot.First
