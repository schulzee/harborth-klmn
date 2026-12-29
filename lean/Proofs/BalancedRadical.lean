import BalancedForm

/-! Schaefer–Štefankovič, §6–8. The generic labels are essential for
the differentiation implication and the diagonal lemma. -/
namespace Harborth.Paper2.Balanced
open Harborth.Paper1
noncomputable section
abbrev F (n : ℕ) := GenField n (ZMod 2)
abbrev W (n : ℕ) := genNodes n (ZMod 2)
variable {n a b : ℕ} {L : Tournament (Fin n)} {f g : F n → F n → F n}

def Rad (L : Tournament (Fin n)) (a b : ℕ) (f : F n → F n → F n) :=
  ∀ g, Box (a+1) (b+1) g → B L (W n) f g = 0

def phi (L : Tournament (Fin n)) (f : F n → F n → F n) :=
  phiTable L (W n) (fun i j => f (W n i) (W n j))

lemma from_phi (size : a+b+3=n) (lo : b ≤ a) (hi : a ≤ b+2) (z : phi L f = 0) :
    Rad L a b f := by
  rintro g ⟨c,e⟩
  have aux (p : Fin (a+1) × Fin (b+1)) :
      B L (W n) f (fun x y => x^p.1.val * y^p.2.val) = 0 := by
    have h := generic_extended_test (by omega : 2*p.2.val ≤ n) (by omega : 2*p.1.val+1 ≤ n)
      L (fun i j => f (W n i) (W n j))
    dsimp only at h
    unfold phi W at z
    rw [z,map_zero,map_zero,mul_zero,add_zero] at h
    exact sq_eq_zero_iff.mp h.symm
  have eq : B L (W n) f g = ∑ p, c p * B L (W n) f (fun x y => x^p.1.val * y^p.2.val) := by
    simp only [B,e,Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun j _ => by ring
  simp [eq,aux]

lemma swap_rad (size : a+b+3=n) (hf : Box (a+1) (b+1) f) (rad : Rad L a b f)
    (hg : Box (a+1) (b+1) g) : B L (W n) g f = 0 := by
  let _ := charP_genField_zmod2 n
  rw [symm L (genNodes_injective _ _) hg hf size.le]
  exact rad g hg

lemma diagonal (size : a+b+3=n) (hf : Box (a+1) (b+1) f) (rad : Rad L a b f) :
    ∀ i, f (W n i) (W n i) = 0 := by
  let _ := charP_genField_zmod2 n
  obtain ⟨c,hc⟩ := hf
  have eq : f = evalBivar c := funext fun x => funext fun y => hc x y
  subst f
  have h : (biformMat L (W n) a b).mulVec c = 0 := by
    apply dotProduct_eq_zero
    intro p
    rw [dotProduct_comm,biformMat_quad]
    have hz := swap_rad size (f:=evalBivar c) ⟨c,hc⟩ rad (g:= evalBivar p) ⟨p,fun _ _ => rfl⟩
    simpa only [B,char2_sub_eq_add,lagWt_eq_lagrangeWeight] using hz
  exact biform_diag_zero_of_ker size L c h

lemma phi_expr (L : Tournament (Fin n)) (sf : ∀ x y, f x y = f y x) :
    B L (W n) (fun x y => (x+y)*(x*f x y)) f = phi L f := by
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [sf (W n j) (W n i)]
  ring

lemma phi_factor (L : Tournament (Fin n)) (sf : ∀ x y, f x y = f y x)
    (h : ∀ x y, g x y = (x+y)*f x y) :
    B L (W n) (fun x y => x*f x y) g = phi L f := by
  rw [← phi_expr L sf]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [h]
  ring

#print axioms from_phi
#print axioms diagonal
end
end Harborth.Paper2.Balanced
