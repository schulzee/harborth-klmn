import OrderFreePoly
import OrderFreeAxisCount

/-! Rank bound in Theorem 8: one coordinate per crossing, one per
retained triangular pair of keys. The input is a transfer of zeros,
not a hypothesis on dimensions. -/
namespace Harborth.OrderFree
open Finset Module
noncomputable section
variable {K : Type} [Field K] {N M : ℕ}
variable (A : Axis N) (P : Axis M) (u : Fin N → K) (s : Fin M → K) (n k : ℕ)

def system : Submodule K (Coeff K n) where
  carrier := {c | (∀ e f, Cross A P e f → eval u s c e f = 0) ∧
    ∀ (r w : Fin n) (a b : Fin k), key A P u s (eval u s c)
      (fun i => u i ^ r.val) (fun p => s p ^ a.val)
      (fun j => u j ^ w.val) (fun q => s q ^ b.val) = 0}
  zero_mem' := by
    constructor
    · intros; simp
    · intros; simp [key,pair,weight]
  add_mem' := by
    intro c d hc hd
    constructor
    · intro e f h
      rw [map_add,Pi.add_apply,Pi.add_apply,hc.1 e f h,hd.1 e f h,add_zero]
    · intro r w a b
      rw [map_add,key_add,hc.2 r w a b,hd.2 r w a b,add_zero]
  smul_mem' := by
    intro t c hc
    constructor
    · intro e f h
      rw [map_smul,Pi.smul_apply,Pi.smul_apply,hc.1 e f h,smul_zero]
    · intro r w a b
      rw [map_smul,key_smul,hc.2 r w a b,mul_zero]

private abbrev NearIx {d : ℕ} (Q : Axis d) :=
  ↥((univ : Finset (Fin d × Fin d)).filter fun t => Q.near t.1 t.2)

private abbrev TriIx (d : ℕ) :=
  ↥((univ : Finset (Fin d × Fin d)).filter fun t => t.1 ≤ t.2)

variable (π : Mat K n) (θ : Mat K k)

private def compressed : Coeff K n →ₗ[K]
    ((NearIx P × NearIx A → K) × (TriIx n × TriIx k → K)) where
  toFun c := (fun t => eval u s c (t.2.val.1,t.1.val.2) (t.2.val.2,t.1.val.1),
    fun t => key A P u s (eval u s c)
      (poly u π t.1.val.1) (poly s θ t.2.val.2)
      (poly u π t.1.val.2) (poly s θ t.2.val.1))
  map_add' := by
    intro c d
    apply Prod.ext <;> funext t <;> simp [key_add]
  map_smul' := by
    intro a c
    apply Prod.ext <;> funext t <;> simp [key_smul]

theorem system_rank
    (transfer : ∀ c : Coeff K n, (∀ e f, Cross A P e f → eval u s c e f = 0) →
      (∀ r a w b, r ≤ w → b ≤ a → key A P u s (eval u s c)
        (poly u π r) (poly s θ a) (poly u π w) (poly s θ b) = 0) →
      c ∈ system A P u s n k) :
    (support n).card ≤ finrank K (system A P u s n k) +
      ((univ : Finset (Fin M × Fin M)).filter fun t => P.near t.1 t.2).card *
      ((univ : Finset (Fin N × Fin N)).filter fun t => A.near t.1 t.2).card +
      (n+1).choose 2 * (k+1).choose 2 := by
  let L := compressed A P u s n k π θ
  have sub : LinearMap.ker L ≤ system A P u s n k := by
    intro c hc
    have eq := LinearMap.mem_ker.mp hc
    apply transfer
    · have order (e f : Grid N M) (a : A.near e.1 f.1) (p : P.near f.2 e.2) :
          eval u s c e f = 0 :=
        congrFun (congrArg Prod.fst eq)
          (⟨(f.2,e.2),mem_filter.mpr ⟨mem_univ _,p⟩⟩,
           ⟨(e.1,f.1),mem_filter.mpr ⟨mem_univ _,a⟩⟩)
      rintro e f (⟨a,p⟩ | ⟨a,p⟩)
      · exact order e f a p
      exact (eval_symm u s c e f).trans (order f e a p)
    · intro r a w b h g
      exact congrFun (congrArg Prod.snd eq)
        (⟨(r,w),mem_filter.mpr ⟨mem_univ _,h⟩⟩,
         ⟨(b,a),mem_filter.mpr ⟨mem_univ _,g⟩⟩)
  have hk := Submodule.finrank_mono sub
  have he := LinearMap.finrank_range_add_finrank_ker L
  have dim : finrank K (Coeff K n) = (support n).card := by simp [Coeff]
  rw [dim] at he
  have bound := (LinearMap.range L).finrank_le
  simp only [finrank_prod,finrank_pi,Fintype.card_prod,TriIx,NearIx,
    Fintype.card_coe,triangle_card] at bound
  rw [← he,add_assoc,add_comm (finrank K (LinearMap.range L))]
  exact Nat.add_le_add hk bound

#print axioms system_rank
end
end Harborth.OrderFree
