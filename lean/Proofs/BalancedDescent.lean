import BalancedRadical

/-! The symmetric descent and the decomposition of the quotient.
Compare Schaefer–Štefankovič, Lemmas 6.3 and 6.4 and Theorem 3. -/
namespace Harborth.Paper2.Balanced
open Harborth.Paper1
noncomputable section
variable {n a b : ℕ} {L : Tournament (Fin n)} {f : F n → F n → F n}

theorem phi_injective (size : a+b+3=n) (lo : b ≤ a) (hi : a ≤ b+2)
    {r s : ℕ} (hr : r ≤ a) (hs : s ≤ b+1) (hf : Box r s f) (sf : ∀ x y, f x y = f y x)
    (z : phi L f = 0) : f = 0 := by
  let _ := charP_genField_zmod2 n
  induction r generalizing f s with
  | zero => exact hf.of_zero (.inl rfl)
  | succ r ih =>
    cases s with
    | zero => exact hf.of_zero (.inr rfl)
    | succ s =>
      have rad := from_phi size lo hi z
      have big := hf.enlarge (by omega : r+1 ≤ a+1) (by omega : s+1 ≤ b+1)
      have d := diagonal size big rad
      obtain ⟨g,hg,eq⟩ := hf.factor (genNodes_injective _ _) (by omega) d
      have sg := symmetric_quotient eq sf
      have test := swap_rad size big rad (hg.shift.enlarge (by omega) (by omega))
      rw [phi_factor L sg eq] at test
      have gz := ih (by omega) (by omega) hg sg test
      funext x y
      simp [eq,gz]

lemma split_h {K : Type} [Field K] [CharP K 2] {w : Fin n → K}
    {h : K → K → K} (hw : Function.Injective w) (deg : a+a < n)
    (hh : Box (a+1) (a+1) h) :
    ∃ u v, Box (a+1) (a+1) u ∧ Box a a v ∧
      (∀ x y, u x y = u y x) ∧ (∀ x y, v x y = v y x) ∧
      (∀ x y, h x y = u x y + x*v x y) := by
  obtain ⟨v,hv,e⟩ := (hh.add hh.flip).factor hw deg (fun i => char2_add_self _)
  have sv := symmetric_quotient e (fun x y => add_comm _ _)
  refine ⟨fun x y => h x y + x*v x y,v,hh.add (hv.shift.enlarge le_rfl (by omega)),
    hv,?_,sv,?_⟩
  · intro x y
    have t : h x y + h y x = (x+y)*v x y := e x y
    rw [add_mul] at t
    dsimp only
    rw [sv y x]
    apply sub_eq_zero.mp
    rw [char2_sub_eq_add,add_add_add_comm,t,char2_add_self]
  · intro x y; simp [add_assoc,char2_add_self]

theorem trivial_radical (size : a+b+3=n) (lo : b ≤ a) (hi : a ≤ b+2)
    (hf : Box (a+1) (b+1) f) (rad : Rad L a b f) : f = 0 := by
  let _ := charP_genField_zmod2 n
  have hw := genNodes_injective n (ZMod 2)
  obtain ⟨h,hh,eq⟩ := hf.factor hw (by omega) (diagonal size hf rad)
  suffices h = 0 by funext x y; simp [eq,this]
  have hh' := hh.enlarge le_rfl lo
  cases a with
  | zero => exact hh.of_zero (.inl rfl)
  | succ a =>
    obtain ⟨u,v,hu,hv,su,sv,decomp⟩ := split_h hw (by omega) hh'
    have orth := orthogonal L hw hu (hv.enlarge (by omega) (by omega)) (by omega) su sv
    have e : B L (W n) f v = B L (W n) (fun x y => (x+y)*u x y) v + phi L v := by
      rw [← phi_expr L sv]
      unfold B
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [eq,decomp]
      ring
    have vz : phi L v = 0 := by
      rw [rad _ (hv.enlarge (by omega) (by omega)),orth,zero_add] at e
      exact e.symm
    have vzero := phi_injective size lo hi (by omega) (by omega) hv sv vz
    have he : h = u := by funext x y; simp [decomp,vzero]
    subst h
    have test := swap_rad size hf rad (hh.shift.enlarge (by omega) (by omega))
    rw [phi_factor L su eq] at test
    exact phi_injective size lo hi le_rfl (by omega) hh su test

#print axioms phi_injective
#print axioms trivial_radical
end
end Harborth.Paper2.Balanced
