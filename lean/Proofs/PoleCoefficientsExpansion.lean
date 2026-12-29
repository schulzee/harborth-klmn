import PoleCoefficientsExtension
namespace Harborth.PoleCoefficients
open Harborth.EvenStage Harborth.Paper1 Finset Harborth.EvenScalar.Grid.Odd
open Harborth.EvenScalar (Grid Mask Tri)
noncomputable section
variable {K : Type} [Field K] [CharP K 2] {a d L : ℕ}
    (G : Grid K (2*a+1) (2*d)) (D : Data K (2*a+1) (2*d))
    (R : Mask K (2*a+1) (2*d)) (C : Fin (2*d) → EdgeVec K (2*a+1) (2*d))

def prepend (f : ℕ) (P : Tri K) : Func K := fun u s v y => u^f * P s v y

def power (u : Fin (2*d) → K) (e : ℕ) := ∑ i, lagrangeWeight u i * u i ^ e

omit [CharP K 2] in
lemma first_row {P : Tri K} {c k : ℕ} (box : P ∈ StripBox K a d c) (hk : k+2 ≤ a)
    (v y : K) :
    ∑ p, lagrangeWeight G.s p * G.s p ^ k * (G.s p-y) * P (G.s p) v y = 0 := by
  let T : Tri K →ₗ[K] K := {
    toFun := fun W => ∑ p, lagrangeWeight G.s p * G.s p ^ k * (G.s p-y) * W (G.s p) v y
    map_add' := by intros; simp [mul_add,sum_add_distrib]
    map_smul' := by
      intro r W; simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
      exact sum_congr rfl fun _ _ => by ring }
  suffices StripBox K a d c ≤ LinearMap.ker T from this box
  apply Submodule.span_le.mpr
  rintro _ ⟨e,g,t,he,hg,ht,rfl⟩
  rw [SetLike.mem_coe,LinearMap.mem_ker]
  have z := difference_sum G.hs y k e (by omega)
  rw [if_neg (by omega)] at z
  rw [← mul_zero (v^g*y^t),← z,Finset.mul_sum]
  simp only [T,LinearMap.coe_mk,AddHom.coe_mk]
  exact sum_congr rfl fun _ _ => by ring

theorem strip_raw (hs : D.x = G.s) (hu : D.u = G.u)
    (hl : ∀ p i q j, D.lift p i q j = R p q j + C i q j)
    {P : Tri K} {c k : ℕ} (box : P ∈ StripBox K a d c) (hk : k+2 ≤ a)
    (f p q l : ℕ) :
    raw D p q k l (prepend f P) = power G.u (p+f) * bracket G R P k q l := by
  simp only [raw,LinearMap.comp_apply,LinearMap.mul_apply',Data.quad,LinearMap.coe_mk,
    AddHom.coe_mk,Pi.mul_apply,mono,prepend,hs,hu,hl,bracket,Grid.H,Grid.wt,Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_comm_cycle]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  let A := lagrangeWeight G.s b * lagrangeWeight G.u j * G.u j ^ q * G.s b ^ l
  let W := fun z i => A * (lagrangeWeight G.u i * G.u i ^ (p+f)) *
    (lagrangeWeight G.s z * G.s z ^ k * (G.s z-G.s b) * P (G.s z) (G.u j) (G.s b))
  calc
    _ = ∑ z, ∑ i, (R z b j + C i b j) * W z i := by
      refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
      unfold W A; ring
    _ = (∑ z, R z b j * ∑ i, W z i) + (∑ i, C i b j * ∑ z, W z i) := by
      simp only [add_mul,Finset.mul_sum,sum_add_distrib]; rw [sum_comm (s:=univ) (f:=fun z i => C i b j * W z i)]
    _ = _ := by
      have hz (i) : ∑ z, W z i = 0 := by
        unfold W; rw [← Finset.mul_sum,first_row G box hk,mul_zero]
      simp only [hz,mul_zero,sum_const_zero,add_zero]
      refine sum_congr rfl fun z _ => ?_
      unfold power
      rw [Finset.mul_sum,Finset.sum_mul]
      refine sum_congr rfl fun i _ => ?_
      unfold W A
      rw [CharTwo.sub_eq_add]
      ring

def Decomposition (a d L : ℕ) (W : Func K) (P : ℕ → Tri K) :=
  (∀ c ≤ L, P c ∈ StripBox K a d c) ∧
    W - ∑ c ∈ range (L+1), prepend (d-1+c) (P c) ∈ Box a (d-2)

theorem expansion (hs : D.x = G.s) (hu : D.u = G.u)
    {B A : Pairing K (2*a+1) (2*d)} (hp : Path A) (hA : D.lift = lift B A)
    (hl : ∀ p i q j, D.lift p i q j = R p q j + C i q j)
    {W : Func K} {P : ℕ → Tri K} (dec : Decomposition a d L W P)
    (hd : 2 ≤ d) {p k : ℕ} (hpd : p ≤ d) (hk : k+2 ≤ a) (q l : ℕ) :
    raw D p q k l W = ∑ c ∈ range (L+1),
      power G.u (p+(d-1+c)) * bracket G R (P c) k q l := by
  have h := raw_small D hp hA (p:=p) (q:=q) (k:=k) (l:=l) dec.2 (by omega) (by omega)
  rw [map_sub,map_sum,sub_eq_zero] at h
  rw [h]
  exact sum_congr rfl fun c hc => strip_raw G D R C hs hu hl
    (dec.1 c (Nat.le_of_lt_succ (mem_range.mp hc))) hk _ _ _ _
end
end Harborth.PoleCoefficients
