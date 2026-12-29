import ThreeOdd47LiftGrid
namespace Harborth.ThreeOdd47.Slot.Lim
open Finset Matrix Module LinearMap
open Harborth.Even47 (F weight)
open Harborth.EvenStage.OrderOne.Shift Harborth.SplitAll Harborth.Even47.Limits
noncomputable section
variable {a b j l m L N : ℕ}
set_option maxHeartbeats 1400000


theorem dual {Z : Type} [Field Z] {u : O a → Z} (hu : Function.Injective u)
    (h : m ≤ 2*a+1) (d : Fin m → Z) :
    ∃ c : O a → Z, ∀ i : Fin m, d i = ∑ p, u p ^ i.val * c p := by
  let D : Matrix (O a) (O a) Z := Matrix.of fun i p => u p ^ i.val
  have inj : Function.Injective D.mulVecLin := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hu
    intro i
    simp_rw [mul_comm (f _)]
    exact congrFun hf i
  let e : O a → Z := fun i => if hi : i.val < m then d ⟨i.val,hi⟩ else 0
  obtain ⟨c,hc⟩ := LinearMap.surjective_of_injective inj e
  refine ⟨c,fun i => ?_⟩
  have he : d i = e ⟨i.val,by omega⟩ := by simp [e]
  rw [he,← hc]
  rfl

variable {P : Coeff a b (a+1-j) (b-j)} {f : Vect a b (a+1-j) (b-j)} {G : B1 a b 1}
lemma mulA (hf : f ∈ spaceA G j) (hj : j ≤ a) :
    ∃ c : O b → O a → Ext a b, ∀ (e : Fin (a+j)) (g : Fin (b+1+j)) (h : Fin (a+b+1)),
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

lemma pow_adjust {Z : Type} [Field Z] (u v : Z) (nu : u ≠ 0)
    (h d : ℕ) (db : d ≤ b) :
    v⁻¹ ^ h * u⁻¹ ^ (b+h-d) = u ^ d * (v*u)⁻¹ ^ h * u⁻¹ ^ b := by
  rw [mul_inv,mul_pow,inv_pow u,inv_pow u,inv_pow u]
  field_simp
  rw [mul_assoc,mul_assoc _ (u^(b+h-d)),← pow_add,← pow_add,show h+b=b+h-d+d by omega]

lemma ratA (hn : Normalized a f P) (hf : f ∈ spaceA G j) (hj : j ≤ a)
    (D : Poly a b) (hD : D ∈ span a b (boxA a b j)) (hd : diagB D) :
    rational G (gridA P) D = 0 := by
  obtain ⟨c,hc⟩ := mulA hf hj
  choose w hw using fun q : O b => dual ((emb a b).injective.comp xin)
    (m:=a+1) (by omega) (fun i => (tau a b * emb a b (y q))⁻¹ ^ i.val)
  let R := ∏ t : O b, emb a b (y t)
  have hz : R ≠ 0 := prod_ne_zero_iff.mpr fun t _ =>
    (map_ne_zero_iff _ (emb a b).injective).mpr (y_ne t)
  suffices he : R * rational G (gridA P) D =
      tau a b ^ (2*a) * ∑ q, ∑ p, ∑ s,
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
    have hw' : (tau a b * emb a b (y q))⁻¹ ^ h =
        ∑ s : O a, emb a b (x s) ^ h * w q s := hw q ⟨h,by omega⟩
    simp only [at_mono,map_mul,map_pow]
    calc
      _ = tau a b ^ (2*a) * emb a b (x p) ^ e * emb a b (y q) ^ g * c q p *
          ((tau a b)⁻¹ ^ h * (emb a b (y q))⁻¹ ^ (b+h-d)) := by ring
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
