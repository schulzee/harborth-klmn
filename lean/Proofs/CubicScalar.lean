import SpokeExtractMain
import FamilyTop
namespace Harborth.BasePaper.Spoke.Cubic
open Harborth.ParallelSmallOdd Harborth.ResidueDouble Coupled Pencil Finset Polynomial
noncomputable section
variable {K : Type} [Field K] {h m n : ℕ}
set_option maxHeartbeats 1600000

lemma scalar_form [CharP K 2] {G : Grid K 11 8}
    {D : TripArc.Stars 11 8 (2*h+1)} {F : PolyMat K 5 4 h}
    (data : Spoke.Data G D F m n 3) (ht : ∀ j, G.t j ≠ 0) :
    ∃ b : K, b ≠ 0 ∧ ∀ r x y, x ≠ 0 → x+y ≠ 0 →
      highest (U F n) 3 r x y = (∏ j, (r + G.t j)) * (r+y) * b := by
  let f := Highest.form (U F n) 3
  have const (r x y) : f r x y = f r 0 y := by
    obtain ⟨p,hp,eq⟩ := Highest.degree_x _ data.sum_high 3 r y
    have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)
    unfold f
    dsimp only at eq
    rw [← eq,← eq,he,eval_C,eval_C]
  obtain ⟨P,hp,eP⟩ := Highest.degree_r (U F n) 3 0 0
  obtain ⟨Q,hq,eQ⟩ := Highest.degree_r (U F n) 3 0 1
  let W : K[X][X] := C P + C (Q-P) * X
  have eq (r x y) : (W.map (evalRingHom r)).eval y = f r x y := by
    rw [const]
    have row : Deg 1 (fun u => (W.map (evalRingHom r)).eval u) := by
      refine ⟨_,?_,fun _ => rfl⟩
      apply natDegree_map_le.trans
      exact natDegree_add_le _ _ |>.trans (max_le (by simp)
        ((natDegree_C_mul_le _ _).trans (by simp)))
    have inj : Function.Injective (![0,1] : Fin 2 → K) := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp
    have e : Deg 1 (f r 0) := Highest.degree_y _ data.sum_high 3 r 0
    rw [row.recover inj y,e.recover inj y]
    refine sum_congr rfl fun i _ => ?_
    fin_cases i <;> simp [W,eP,eQ,f]
  have cap : Family.cap W 9 1 := by
    constructor
    · intro k
      cases k with
      | zero => simpa [W] using hp
      | succ k =>
        cases k with
        | zero => simpa [W] using (natDegree_sub_le Q P).trans (max_le hq hp)
        | succ k => simp [W]
    · exact natDegree_add_le _ _ |>.trans (max_le (by simp)
        ((natDegree_C_mul_le _ _).trans (by simp)))
  have nz : W ≠ 0 := by
    obtain ⟨r,i,j,hij⟩ := data.ne
    intro z
    apply hij
    rw [← Highest.form_eq _ data.sum_high _ _ _ _ (ht j) (sum_ne G i j)]
    change f _ _ _ = 0
    rw [← eq,z]
    simp
  have inc : Family.Incidence G.t G.s W := by
    refine ⟨G.ht,G.hs,fun i j => G.diff j i,?_,?_⟩
    · intro i j
      rw [eq _ (G.t i)]
      exact data.vertical ht i _
    · intro i
      rw [eq _ 0]
      exact data.horizontal ht (by decide) i _
  obtain ⟨b,hb,fac⟩ := Family.scalar (K:=K) ⟨G.t,G.s,W,nz,cap,inc⟩
  refine ⟨b,hb,?_⟩
  intro r x y hx hxy
  rw [← Highest.form_eq _ data.sum_high _ _ _ _ hx hxy]
  change f r x y = _
  change W = C (Family.nodePoly G.t) * ((X-C X)*C (C b)) at fac
  rw [← eq,fac]
  have e : (Family.nodePoly G.t).eval r = ∏ j, (r + G.t j) := by
    rw [Family.nodePoly,eval_prod]
    simp [CharTwo.sub_eq_add]
  simp [e,CharTwo.sub_eq_add,add_comm,mul_assoc,eval_prod]

#print axioms scalar_form
end
end Harborth.BasePaper.Spoke.Cubic
