import SevenRowDefs
import ResidueDoubleBasics
namespace Harborth.BasePaper.Spoke.Seven
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage Finset
noncomputable section
open scoped Classical
variable {K : Type} [Field K] {d i : ℕ}
set_option maxHeartbeats 2200000
variable (D : Data K 7 (2*d)) (r : Fin 7) (t : Fin (2*d))
variable {J : Coeff K 3 d 2} {W : Raw K d}

open Harborth.ResidueDouble

lemma raw_deg (cap : CapsAtRaw i W) (u v : K) :
    Deg 4 (fun s => rawEval W u s v s) := by
  unfold rawEval
  apply Deg.sum; intro p; apply Deg.sum; intro q
  by_cases z : W p q = 0
  · exact ⟨0,by simp,by simp [z]⟩
  have hz := (cap p q z).2.2.1
  refine ⟨Polynomial.C (W p q * u ^ p.1.val * v ^ q.1.val) *
    Polynomial.X ^ (p.2.val + q.2.val),(Polynomial.natDegree_C_mul_le _ _).trans
      (by rw [Polynomial.natDegree_X_pow]; omega),?_⟩
  intro s
  simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,
    Polynomial.eval_X,term,pow_add]
  ring

lemma raw_trace (hd : 3 ≤ d) (cap : CapsAtRaw i W) (sy : ∀ p q, W p q = W q p) (s : K) :
    ∃ Q : Tri K (2*d), Tri.Sym Q ∧ Tri.Width d Q ∧
      ∀ u v, rawEval W u s v s = Tri.value Q u v := by
  let T (f g : Fin (d+2)) := ∑ e, ∑ h, W (f,e) (g,h) * s^e.val * s^h.val
  have st (f g) : T f g = T g f := by
    unfold T
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [sy]; ring
  let Q : Tri K (2*d) := fun a b =>
    if ha : a.val < d+2 then if hb : b.val < d+2 then T ⟨_,ha⟩ ⟨_,hb⟩ else 0 else 0
  refine ⟨Q,?_,?_,?_⟩
  · intro a b
    dsimp [Q]; split_ifs <;> first | exact st _ _ | rfl
  · intro a b ne
    unfold Q at ne
    split_ifs at ne with ha hb <;> try contradiction
    by_contra h
    apply ne
    refine sum_eq_zero fun e _ => sum_eq_zero fun k _ => ?_
    have z : W (⟨a.val,ha⟩,e) (⟨b.val,hb⟩,k) = 0 := by
      by_contra nz
      exact h ⟨(cap _ _ nz).1,(cap _ _ nz).2.1⟩
    rw [z,zero_mul,zero_mul]
  intro u v
  let f : Fin (d+2) → Fin (2*d) := Fin.castLE (by omega)
  have hi : Function.Injective f := fun _ _ e => Fin.ext (congrArg (Fin.val (n:=2*d)) e)
  simp only [rawEval,Fintype.sum_prod_type,Tri.value]
  apply Fintype.sum_of_injective f hi
  · intro a ha
    have z : ¬a.val < d+2 := fun e => ha ⟨⟨_,e⟩,rfl⟩
    simp [Q,z]
  intro a
  rw [sum_comm]
  apply Fintype.sum_of_injective f hi
  · intro b hb
    have z : ¬b.val < d+2 := fun e => hb ⟨⟨_,e⟩,rfl⟩
    simp [Q,z]
  intro b
  simp only [Q,f,Fin.val_castLE,dif_pos a.isLt,dif_pos b.isLt,T,sum_mul,term]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
end
end Harborth.BasePaper.Spoke.Seven
