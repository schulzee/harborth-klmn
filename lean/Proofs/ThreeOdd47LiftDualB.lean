import ThreeOdd47LiftDual
import ThreeOdd47LiftGridB
namespace Harborth.ThreeOdd47.Slot.Lim
open Finset Matrix Module LinearMap
open Harborth.Even47 (F weight)
open Harborth.EvenStage.OrderOne.Shift Harborth.SplitAll Harborth.Even47.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

variable {P : Coeff a b (a-j) (b+1-j)} {f : Vect a b (a-j) (b+1-j)} {G : B1 a b 1}
lemma mulB (hf : f ∈ spaceB G j) (hj : j ≤ b) :
    ∃ c : O a → O b → Ext a b, ∀ (e : Fin (a+1+j)) (g : Fin (b+j)) (h : Fin (a+b+1)),
      raw G labB f e.val g.val h.val =
      ∑ q : O a, emb a b (x q) ^ e.val * (emb a b (x q))⁻¹ ^ h.val *
        ∑ p : O b, emb a b (y p) ^ g.val * c q p := by
  obtain ⟨d,k⟩ := hf.2
  choose c hc using fun q : O a => dual ((emb a b).injective.comp yin)
    (m:=b+j) (by omega) (fun i => d (q,i))
  refine ⟨c,?_⟩
  intro e g h
  rw [← raw_eval G labB f e g h,← k]
  simp only [mulVecLin_apply,mulVec,dotProduct,transpose_apply,evalA,of_apply]
  simp [labB,Fintype.sum_prod_type,ite_mul]
  apply sum_congr rfl; intro q _
  rw [hc q g];rfl

lemma ratB (hn : Normalized b f P) (hf : f ∈ spaceB G j) (hj : j ≤ b)
    (D : Poly a b) (hD : D ∈ span a b (boxB a b j)) (hd : diagA D) :
    rational G (gridB P) D = 0 := by
  obtain ⟨c,hc⟩ := mulB hf hj
  choose w hw using fun q : O a => dual ((emb a b).injective.comp yin)
    (m:=b+1) (by omega) (fun i => (tau a b * emb a b (x q))⁻¹ ^ i.val)
  let R := ∏ t : O a, emb a b (x t)
  have hz : R ≠ 0 := prod_ne_zero_iff.mpr fun t _ =>
    (map_ne_zero_iff _ (emb a b).injective).mpr (x_ne t)
  suffices he : R * rational G (gridB P) D =
      tau a b ^ (2*b) * ∑ q, ∑ p, ∑ s,
        emb a b (atPair (q,p) (q,s) D) * c q p * w q s * (emb a b (x q))⁻¹ ^ a by
    apply mul_left_cancel₀ hz
    rw [he]
    simp [hd _ _ _]
  clear hd
  induction hD using Submodule.span_induction with
  | mem z h =>
    obtain ⟨e,g,h,d,⟨hg,he,db,ha⟩,rfl⟩ := h
    unfold R
    rw [rationalB G hn e g h d ha db,
      hc ⟨e,by omega⟩ ⟨g,hg⟩ ⟨a+d-h,by omega⟩]
    simp only [mul_sum]
    apply sum_congr rfl;intro q _
    apply sum_congr rfl;intro p _
    have hw' : (tau a b * emb a b (x q))⁻¹ ^ d =
        ∑ s : O b, emb a b (y s) ^ d * w q s := hw q ⟨d,by omega⟩
    simp only [at_mono,map_mul,map_pow]
    calc
      _ = tau a b ^ (2*b) * emb a b (y p) ^ g * emb a b (x q) ^ e * c q p *
          ((tau a b)⁻¹ ^ d * (emb a b (x q))⁻¹ ^ (a+d-h)) := by ring
      _ = _ := by
        rw [pow_adjust _ _ ((map_ne_zero_iff _ (emb a b).injective).mpr (x_ne q)) d h ha,hw']
        simp only [mul_sum,sum_mul]
        apply sum_congr rfl;intros;ring
  | zero => simp [rational]
  | add x y _ _ ex ey => simp only [rational,map_add,mul_add,add_mul,sum_add_distrib] at *;rw [ex,ey]
  | smul r x _ ex =>
    convert congrArg (emb a b r * ·) ex using 1 <;>
      simp only [rational,map_smul,smul_eq_mul,map_mul,mul_sum] <;>
      repeat' (apply sum_congr rfl;intros)
    all_goals ring
#print axioms ratB
