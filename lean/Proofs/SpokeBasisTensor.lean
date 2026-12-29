import SpokeBasisTri
namespace Harborth.BasePaper.Spoke
open Pencil Finset Harborth.Upper
noncomputable section
variable {T : Type} [Field T] {a d h l m n : ℕ}

private def idx (a d h : ℕ) :=
  (monIdx a d h).trans (Index.equiv a d h).symm

private def rowMap (ε : T) :
    (Index a d h → T) →ₗ[T] (Fin (Harborth.BasePaper.h a d h) → T) where
  toFun x t := changeRow ε x (idx a d h t)
  map_add' := by intros; funext; simp
  map_smul' := by intros; funext; simp

private theorem onto {ε : T} (he : ε ≠ 0) : Function.Surjective (rowMap (a:=a) (d:=d) (h:=h) ε) := by
  intro y
  obtain ⟨x,hx⟩ := (basisEquiv he).surjective (y ∘ (idx a d h).symm)
  exact ⟨x,funext fun i => (congrFun hx (idx a d h i)).trans (by simp)⟩

private theorem expand {I : Type} [Fintype I] [DecidableEq I] {b : ℕ}
    (L : (I → T) →ₗ[T] (Fin b → T)) (f : Tensor T b) (x y : I → T) :
    ∑ i, ∑ j, pairing f (L (Pi.single i 1)) (L (Pi.single j 1)) * x i * y j =
      pairing f (L x) (L y) := by
  let B : (I → T) →ₗ[T] (I → T) →ₗ[T] T := {
    toFun x := {
      toFun y := pairing f (L x) (L y)
      map_add' := by intros; simp [pairing,mul_add,sum_add_distrib]
      map_smul' := by
        intros; simp only [pairing,map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
        refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
        ring }
    map_add' := by
      intros; apply LinearMap.ext; intro
      simp [pairing,add_mul,mul_add,sum_add_distrib]
    map_smul' := by
      intros; apply LinearMap.ext; intro
      simp only [pairing,map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum,
        LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply]
      refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
      ring }
  have z (w : I → T) : w = ∑ j, w j • Pi.single j (1 : T) := by
    funext j
    simp [Finset.sum_apply,Pi.single_apply]
  change _ = B x y
  conv => rhs; rw [z x,z y]
  simp only [map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul,mul_sum]
  conv => rhs; rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change _ = y j * (x i * pairing f (L (Pi.single i 1)) (L (Pi.single j 1)))
  ring

variable [CharP T 2]
theorem obstruction (L : Nodes T l m n) (D : TripArc.Stars l m n)
    (bad : ¬ Joint L D a d h) {ε : T} (he : ε ≠ 0)
    (v : Edge l m n → Index a d h → T) (scale : Edge l m n → T)
    (ev : ∀ e i, v e i = scale e * basis ε (point L e).1 (point L e).2 i) :
    ∃ F : Index a d h → Index a d h → T, F ≠ 0 ∧ (∀ i j, F i j = F j i) ∧
    (∀ i, F i i = 0) ∧ ∀ e f, Meets D e f → ∑ i, ∑ j, F i j * v e i * v f j = 0 := by
  rw [joint_iff] at bad
  push Not at bad
  obtain ⟨f,hf,nf⟩ := bad
  let R := rowMap (a:=a) (d:=d) (h:=h) ε
  let A := hollow T _ f
  let F (i j : Index a d h) := pairing A (R (Pi.single i 1)) (R (Pi.single j 1))
  refine ⟨F,?_,fun _ _ => pair_symm ..,fun _ => pair_diag ..,?_⟩
  · intro hF
    have van (x y) : pairing A x y = 0 := by
      obtain ⟨x,rfl⟩ := onto (a:=a) (d:=d) (h:=h) he x
      obtain ⟨y,rfl⟩ := onto (a:=a) (d:=d) (h:=h) he y
      rw [← expand]
      change (∑ i, ∑ j, F i j * x i * y j) = 0
      simp [hF]
    apply nf
    funext q
    obtain ⟨j,i⟩ := q
    let k : Fin (Harborth.BasePaper.h a d h) := ⟨i.val,lt_trans i.isLt j.isLt⟩
    have z := van (Pi.single k 1) (Pi.single j 1)
    simp [pairing,Pi.single_apply,mul_ite] at z
    simp only [A,hollow,LinearMap.coe_mk,AddHom.coe_mk,Matrix.of_apply,
      dif_pos (show k.val < j.val from i.isLt),dif_neg (show ¬j.val < k.val from not_lt.mpr i.isLt.le),
      add_zero] at z
    exact z
  · intro e g hm
    have tr (e : Edge l m n) : R (v e) = scale e • row L a d h e := by
      have hx : (point L e).1 ≠ 0 := by
        rcases e with ⟨i,j⟩|(⟨j,k⟩|⟨k,i⟩)
        · exact L.nt j
        · exact L.nt j
        exact div_ne_zero (L.ns i) (L.nw k)
      have vv : v e = scale e • (basis ε (point L e).1 (point L e).2 : Index a d h → T) :=
        funext (ev e)
      rw [vv,map_smul]
      apply congrArg (scale e • ·)
      funext i
      have r := triangular he _ (point L e).2 hx (idx a d h i)
      have m : (idx a d h i).mon = monIdx a d h i := (Index.equiv a d h).apply_symm_apply _
      rw [m] at r
      exact r
    change (∑ i, ∑ j, pairing A (R (Pi.single i 1)) (R (Pi.single j 1)) * v e i * v g j) = 0
    rw [expand,tr,tr]
    have z := hf e g hm
    rw [← mul_zero (scale e * scale g),← z]
    simp only [atPair,pairing,A,Pi.smul_apply,smul_eq_mul,mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
#print axioms obstruction
end
end Harborth.BasePaper.Spoke
