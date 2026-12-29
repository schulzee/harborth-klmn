import SpokeBasisTri
import SpokeBasisPoly

namespace Harborth.BasePaper.Pencil
open Harborth.ParallelSmallOdd Polynomial
noncomputable section
variable {a d h : ℕ} {K : Type} [Field K]

private lemma grid_scale (ε x y : K) (he : ε ≠ 0) (hx : x ≠ 0) (i : Spoke.Index a d h) :
    ε ^ (h-i.k) * Spoke.gg i x y =
      (ε^h / x^h / (y/x + 1)^h) * Spoke.basis ε x y i := by
  have e : ε ^ h = ε ^ (h-i.k) * ε ^ min i.k h := by
    rw [← pow_add,show h-i.k + min i.k h = h by omega]
  unfold Spoke.gg Spoke.basis
  rw [e,pow_add x h]
  simp only [div_eq_mul_inv]
  field_simp

private lemma radial_scale [CharP K 2] (ε x y w z : K) (he : ε ≠ 0)
    (hw : w = 1 + ε*z) (ratio : y/x = w) (i : Spoke.Index a d h) :
    Spoke.basis ε x y i =
      x^h * ε^(i.k-h) * w^(i.j-d) * (x^i.j * z^i.k) := by
  have e : ε ^ i.k = ε ^ (i.k-h) * ε ^ min i.k h := by
    rw [← pow_add, show i.k-h + min i.k h = i.k by omega]
  have wz : w + 1 = ε*z := by
    rw [hw,add_comm 1,add_assoc,CharTwo.add_self_eq_zero,add_zero]
  unfold Spoke.basis
  rw [ratio,wz,mul_pow,e,pow_add x h]
  field_simp

private lemma hor_scale (x w z ε : K) (hw : w ≠ 0) (i : Spoke.Index a d h) :
    ε ^ (i.k-h) * w^(a+d-i.j+(i.j-d)) * (x^i.j*z^i.k) =
    w^(a+d) * (ε^(i.k-h) * w^(i.j-d) * ((x/w)^i.j*z^i.k)) := by
  rw [pow_add,div_pow,show w^(a+d) = w^(a+d-i.j)*w^i.j by
    rw [← pow_add,Nat.sub_add_cancel i.hj]]
  field_simp

theorem spoke_sample [CharP K 2] (G : Grid K (2*a+1) (2*d)) (z : Fin (2*h+1) → K)
    (L : Nodes (FractionRing K[X]) (2*a+1) (2*d) (2*h+1))
    (hs : ∀ i, L.s i = algebraMap K[X] _ (C (G.s i)))
    (ht : ∀ j, L.t j = algebraMap K[X] _ (C (G.t j)))
    (hw : ∀ k, L.w k = algebraMap K[X] _ (1 + X * C (z k))) :
    ∃ scale : Harborth.Upper.Edge (2*a+1) (2*d) (2*h+1) → FractionRing K[X],
      ∀ e i, algebraMap K[X] _ (Spoke.sample G z e i) =
        scale e * Spoke.basis (algebraMap K[X] _ X) (point L e).1 (point L e).2 i := by
  let φ := algebraMap K[X] (FractionRing K[X])
  let ε := φ X
  have he : ε ≠ 0 := (map_ne_zero_iff φ (IsFractionRing.injective _ _)).mpr X_ne_zero
  let := (RingHom.charP_iff_charP (φ.comp C) 2).mp (inferInstanceAs (CharP K 2))
  have wz (k) : L.w k = 1 + ε * φ (C (z k)) := by
    rw [hw,map_add,map_one,map_mul]
  refine ⟨fun e => match e with
    | .inl (r,t) => ε^h / (L.t t)^h / (L.s r / L.t t + 1)^h
    | .inr (.inl (t,_)) => ((L.t t)^h)⁻¹
    | .inr (.inr (k,r)) => (L.w k)^(a+d) / (L.s r / L.w k)^h, ?_⟩
  rintro (⟨r,t⟩ | (⟨t,k⟩ | ⟨k,r⟩)) i
  · let ψ := φ.comp C
    have sm : ψ (G.s r) = L.s r := (hs r).symm
    have tm : ψ (G.t t) = L.t t := (ht t).symm
    change φ (X^(h-i.k) * C (Spoke.gg i (G.t t) (G.s r))) = _
    rw [map_mul,map_pow]
    have eq : ψ (Spoke.gg i (G.t t) (G.s r)) = Spoke.gg i (L.t t) (L.s r) := by
      simp only [Spoke.gg,map_div₀,map_pow,map_mul,map_add,map_one,sm,tm]
    change ε^(h-i.k) * ψ (Spoke.gg i (G.t t) (G.s r)) = _
    rw [eq]
    exact grid_scale ε (L.t t) (L.s r) he (L.nt t) i
  · simp only [Spoke.sample,Spoke.sp,point,Grid.w,Sum.elim_inr,map_mul,map_pow,← hw,← ht]
    rw [radial_scale _ _ _ _ _ he (wz k) (mul_div_cancel_right₀ _ (L.nt t)) i]
    unfold ε φ
    field_simp [L.nt t]
  · simp only [Spoke.sample,Spoke.sp,point,Grid.w,Sum.elim_inl,map_mul,map_pow,← hw,← hs]
    have eq : L.s r / (L.s r / L.w k) = L.w k := by field_simp [L.ns r,L.nw k]
    rw [radial_scale _ _ _ _ _ he (wz k) eq i]
    rw [hor_scale _ _ _ _ (L.nw k) i]
    unfold ε φ
    field_simp [L.ns r,L.nw k]

#print axioms spoke_sample
end
end Harborth.BasePaper.Pencil
