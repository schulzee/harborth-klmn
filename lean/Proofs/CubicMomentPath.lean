import CubicMomentCollapse
import CubicSecondDivide
namespace Harborth.BasePaper.Spoke.Cubic
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage Finset
noncomputable section
variable {K : Type} [Field K]

variable (D : EvenStage.Data K 11 8) (r : Fin 11) (t : Fin 8) (η : Fin 11 → Fin 8 → Bool)
variable (C : Coeff K 5 4 3)

def traceInput (J : Func K) (p q k l : ℕ) : Func K :=
  fun u s v y => J u s v y * s^k * y^l * (u^p * v^q + u^q * v^p)

lemma bounds (z : Atom 5 4 3) :
    z.val.1.1.val + z.val.2.1.val ≤ 6 ∧
    z.val.1.1.val + z.val.2.2.val ≤ 6 ∧ z.val.2.1.val + z.val.1.2.val ≤ 6 := by
  have h := z.property.2
  unfold orig caps at h
  dsimp at h
  omega

lemma traceInput_prod (a b : Slot 5 4 3) (p q k l : ℕ) :
    traceInput (fun u s v y : K => term a u s * term b v y) p q k l =
      mono (a.1.val+p) (a.2.val+k) (b.1.val+q) (b.2.val+l) +
      mono (a.1.val+q) (a.2.val+k) (b.1.val+p) (b.2.val+l) := by
  funext u s v y
  simp only [traceInput,term,Pi.add_apply,mono,pow_add]
  ring

lemma collapse_path (col : Collapse D t η) (p q k l : ℕ) (hp : p ≤ 4)
    (hq : q ≤ 3) (hk : k ≤ 3) (hl : l ≤ 7) (hpl : p+l ≤ 10) :
    D.quad (EvenStage.lift D.matrix (root r t)) (traceInput (eval C) p q k l) =
      correction D η (traceInput (eval C) p q k l) := by
  have ex : traceInput (eval C) p q k l = ∑ z, C z •
      (traceInput (fun u s v y => term z.val.1 u s * term z.val.2 v y) p q k l -
       traceInput (fun u s v y => term z.val.2 u s * term z.val.1 v y) p q k l) := by
    funext u s v y
    simp only [traceInput,eval,alt,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [ex,map_sum,map_sum]
  refine sum_congr rfl fun z _ => ?_
  obtain ⟨a,b,c⟩ := bounds z
  simp only [traceInput_prod,map_smul,map_sub,map_add]
  rw [collapse_mono D r t η col _ _ _ _ (by omega) (by omega) (by omega),
      collapse_mono D r t η col _ _ _ _ (by omega) (by omega) (by omega),
      collapse_mono D r t η col _ _ _ _ (by omega) (by omega) (by omega),
      collapse_mono D r t η col _ _ _ _ (by omega) (by omega) (by omega)]

lemma first [CharP K 2] (s : K) :
    ∃ Q : Tri K 8, Tri.Sym Q ∧ (∀ i j, Q i j ≠ 0 → i.val+j.val ≤ 5) ∧
      ∀ u v, eval C u s v s = (u-v)*Tri.value Q u v := by
  have div : Tri.Quot 7 6 (fun u v => eval C u s v s) := by
    unfold eval
    apply Tri.quot_sum (fun z u v => C z * alt z u s v s)
    intro z
    have hz := bounds z
    have h := z.property.1
    have q := (tight_basis (K:=K) (n:=7) (b:=6)
      z.val.2.1.val z.val.1.1.val (by omega) (by omega) (by omega)).scale
      (C z * s ^ z.val.1.2.val * s ^ z.val.2.2.val)
    convert q using 1
    funext u v
    simp only [alt,EvenStage.term,CharTwo.sub_eq_add]
    ring
  obtain ⟨Q,sym,cap,_,eq⟩ := div
  refine ⟨Extract.extendTri 8 Q,Extract.ext_sym sym,?_,?_⟩
  · intro i j ne
    unfold Extract.extendTri at ne
    split at ne
    · have bound := cap _ _ ne
      dsimp at bound; omega
    contradiction
  intro u v
  rw [CharTwo.sub_eq_add,Extract.ext_value (show 7 ≤ 8 by decide)]
  exact eq u v

#print axioms collapse_path
#print axioms first
end
end Harborth.BasePaper.Spoke.Cubic
