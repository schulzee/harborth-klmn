import TwoOdd47LiftGoal
namespace Harborth.TwoOdd47
open Harborth.ThreeOdd47 Harborth.ThreeOdd47.Slot
open Harborth.ThreeOdd47.Slot.Lim (diagA diagB topA topB inside S Tm labA labB
  evalA evalB moment reduced Normalized Vect Coeff raw emb tau Ext Index value)
open Finset Matrix Module LinearMap
open Harborth.Even47 (F weight)
open Harborth.EvenStage.OrderOne.Shift Harborth.SplitAll Harborth.Even47.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000

open Harborth.ThreeOdd47.Slot.Lim (dual raw_eval x_ne y_ne gridA gridB rational rationalA rationalB pow_adjust)
variable {P : Coeff a b (a+1-j) (b+1-j)} {f : Vect a b (a+1-j) (b+1-j)} {G : B1 a b 1}
lemma mulA (hf : f ∈ spaceA G j) (hj : j ≤ a) :
    ∃ c : O b → O a → Ext a b, ∀ (e : Fin (a+j)) (g : Fin (b+j)) (h : Fin (a+b+1)),
      raw G labA f e.val g.val h.val =
      ∑ q : O b, emb a b (y q) ^ g.val * (emb a b (y q))⁻¹ ^ h.val *
        ∑ p : O a, emb a b (x p) ^ e.val * c q p := by
  obtain ⟨d,k⟩ := hf.2
  choose c hc using fun q : O b => dual ((emb a b).injective.comp xin)
    (m:=a+j) (by omega) (fun i => d (q,i))
  refine ⟨c,?_⟩
  intro e g h
  rw [← raw_eval G labA f e g h,← k]
  simp only [mulVecLin_apply,mulVec,dotProduct,transpose_apply,evalB,of_apply]
  simp [labA,Fintype.sum_prod_type,ite_mul]
  apply sum_congr rfl; intro q _
  rw [hc q e];rfl

lemma ratA (hn : Normalized a f P) (hf : f ∈ spaceA G j) (hj : j ≤ a)
    (D : Poly a b) (hD : D ∈ span a b (box a b j)) (hd : diagB D) :
    rational G (gridA P) D = 0 := by
  obtain ⟨c,hc⟩ := mulA hf hj
  choose w hw using fun q : O b => dual ((emb a b).injective.comp xin)
    (m:=a+1) (by omega) (fun i => (Lim.tau a b * emb a b (y q))⁻¹ ^ i.val)
  let R := ∏ t : O b, emb a b (y t)
  have hz : R ≠ 0 := prod_ne_zero_iff.mpr fun t _ =>
    (map_ne_zero_iff _ (emb a b).injective).mpr (y_ne t)
  suffices he : R * rational G (gridA P) D =
      Lim.tau a b ^ (2*a) * ∑ q, ∑ p, ∑ s,
        emb a b (atPair (p,q) (s,q) D) * c q p * w q s * (emb a b (y q))⁻¹ ^ b by
    apply mul_left_cancel₀ hz
    rw [he]
    simp [hd _ _ _]
  clear hd
  induction hD using Submodule.span_induction with
  | mem z h =>
    obtain ⟨e,g,h,d,⟨he,hg,ha,db⟩,rfl⟩ := h
    unfold R
    rw [rationalA G hn e g h d ha db,
      hc ⟨e,he⟩ ⟨g,by omega⟩ ⟨b+h-d,by omega⟩]
    simp only [mul_sum]
    apply sum_congr rfl;intro q _
    apply sum_congr rfl;intro p _
    have hw' : (Lim.tau a b * emb a b (y q))⁻¹ ^ h =
        ∑ s : O a, emb a b (x s) ^ h * w q s := hw q ⟨h,by omega⟩
    simp only [at_mono,map_mul,map_pow]
    calc
      _ = Lim.tau a b ^ (2*a) * emb a b (x p) ^ e * emb a b (y q) ^ g * c q p *
          ((Lim.tau a b)⁻¹ ^ h * (emb a b (y q))⁻¹ ^ (b+h-d)) := by ring
      _ = _ := by
        rw [pow_adjust _ _ ((map_ne_zero_iff _ (emb a b).injective).mpr (y_ne q)) h d db,hw']
        simp only [mul_sum,sum_mul]
        apply sum_congr rfl;intros;ring
  | zero => simp [rational]
  | add x y _ _ ex ey => simp only [rational,map_add,mul_add,add_mul,sum_add_distrib] at *;rw [ex,ey]
  | smul r x _ ex =>
    convert congrArg (emb a b r * ·) ex using 1 <;>
      simp only [rational,map_smul,smul_eq_mul,map_mul,mul_sum] <;>
      repeat' (apply sum_congr rfl;intros)
    all_goals ring
#print axioms ratA
lemma mulB (hf : f ∈ spaceB G j) (hj : j ≤ b) :
    ∃ c : O a → O b → Ext a b, ∀ (e : Fin (a+j)) (g : Fin (b+j)) (h : Fin (a+b+1)),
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
    (D : Poly a b) (hD : D ∈ span a b (box a b j)) (hd : diagA D) :
    rational G (gridB P) D = 0 := by
  obtain ⟨c,hc⟩ := mulB hf hj
  choose w hw using fun q : O a => dual ((emb a b).injective.comp yin)
    (m:=b+1) (by omega) (fun i => (Lim.tau a b * emb a b (x q))⁻¹ ^ i.val)
  let R := ∏ t : O a, emb a b (x t)
  have hz : R ≠ 0 := prod_ne_zero_iff.mpr fun t _ =>
    (map_ne_zero_iff _ (emb a b).injective).mpr (x_ne t)
  suffices he : R * rational G (gridB P) D =
      Lim.tau a b ^ (2*b) * ∑ q, ∑ p, ∑ s,
        emb a b (atPair (q,p) (q,s) D) * c q p * w q s * (emb a b (x q))⁻¹ ^ a by
    apply mul_left_cancel₀ hz
    rw [he]
    simp [hd _ _ _]
  clear hd
  induction hD using Submodule.span_induction with
  | mem z h =>
    obtain ⟨e,g,h,d,⟨he,hg,ha,db⟩,rfl⟩ := h
    unfold R
    rw [rationalB G hn e g h d ha db,
      hc ⟨e,by omega⟩ ⟨g,hg⟩ ⟨a+d-h,by omega⟩]
    simp only [mul_sum]
    apply sum_congr rfl;intro q _
    apply sum_congr rfl;intro p _
    have hw' : (Lim.tau a b * emb a b (x q))⁻¹ ^ d =
        ∑ s : O b, emb a b (y s) ^ d * w q s := hw q ⟨d,by omega⟩
    simp only [at_mono,map_mul,map_pow]
    calc
      _ = Lim.tau a b ^ (2*b) * emb a b (y p) ^ g * emb a b (x q) ^ e * c q p *
          ((Lim.tau a b)⁻¹ ^ d * (emb a b (x q))⁻¹ ^ (a+d-h)) := by ring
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
