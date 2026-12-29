import PencilSpectralGlues
import PencilMeetDefs

namespace Harborth.BasePaper.Pencil.Spectrum
open Harborth.Upper Harborth.Ribbon
open scoped Classical
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a b c : ℕ}
  (L : Labels K a b c) (D : Drawing a b c) (z : Z K a b c)

def J (e : E a b c) : End K a b c where
  toFun y := (μ L e * (pairing z (X L e) y + pairing z y (X L e))) • X L e
  map_add' y w := by
    simp only [pairing,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]
    rw [add_add_add_comm,add_smul]
  map_smul' r y := by
    have left : pairing z (X L e) (r • y) = r * pairing z (X L e) y := by
      simp only [pairing,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    have right : pairing z (r • y) (X L e) = r * pairing z y (X L e) := by
      simp only [pairing,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [left,right,← mul_add,mul_left_comm,smul_smul,RingHom.id_apply]

lemma J_self (e) : J L z e (X L e) = 0 := by
  simp [J,CharTwo.add_self_eq_zero]

lemma J_other (hx : ∀ e d, Meet D e d → atPair L a b c (symmMap K _ z) e d = 0)
    {e d} (h : Meet D e d) : J L z e (X L d) = 0 := by
  have hz := hx e d h
  unfold atPair at hz
  rw [pair_J] at hz
  simp [J,X,hz]

lemma test_linear (A : End K a b c) (i : Id a b c) :
    Test L (fun e => A (X L e) i) := by
  have sum (x : Space K a b c) : A x i = ∑ r, x r * A (Pi.single r 1) i := by
    have he : x = ∑ r, x r • (Pi.single r 1 : Space K a b c) := by
      funext j
      simp [Finset.sum_apply,Pi.single_apply]
    calc
      _ = A (∑ r, x r • Pi.single r 1) i := by rw [← he]
      _ = _ := by simp [map_sum,Finset.sum_apply]
  rw [at_vertex]
  intro v j
  simp only [sum (X L _),Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero (fun r _ => ?_)
  rw [← zero_mul (A (Pi.single r 1) i),← xcycle L v r j,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma J_cycle (d) (i : Id a b c) :
    cycle PL.first PL.lastV (fun e => J L z e (X L d) i) := by
  let A : End K a b c := {
    toFun := fun y => (pairing z y (X L d) + pairing z (X L d) y) • (Pi.single i 1)
    map_add' := by
      intros
      simp only [pairing,Pi.add_apply,mul_add,add_mul,Finset.sum_add_distrib]
      rw [add_add_add_comm,add_smul]
    map_smul' := by
      intro r y
      rw [RingHom.id_apply,smul_smul]
      congr 1
      simp only [pairing,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,mul_add]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring }
  have h := test_linear L A i (monIdx a b c i)
  simpa only [J,A,LinearMap.coe_mk,AddHom.coe_mk,Pi.smul_apply,smul_eq_mul,
    Pi.single_eq_same,mul_one,X,row,mul_assoc] using h

omit [CharP K 2] in
lemma X_ne (e) : X L e ≠ 0 := by
  let u : Mon a b c := ⟨(⟨c,by omega⟩,⟨0,by omega⟩),by simp⟩
  obtain ⟨i,h⟩ := (monIdx a b c).surjective u
  have ne : (point L e).1 ≠ 0 := by
    rcases e with ⟨i,j⟩ | (⟨j,k⟩ | ⟨k,i⟩)
    · exact L.nt j
    · exact L.nt j
    · exact div_ne_zero (L.ns i) (L.nw k)
  intro he
  have ht := congrFun he i
  simp [X,row,h,ev,ne,u,r,s] at ht

#print axioms J_cycle
end
end Harborth.BasePaper.Pencil.Spectrum
