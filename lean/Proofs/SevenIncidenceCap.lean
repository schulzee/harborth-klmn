import SevenIncidenceTop
import FiveConvexDeltaField

/-! Degree transfer across a scaled specialization. Work on the column
nodes, where interpolation commutes with the row inversion. -/
namespace Harborth.BasePaper.Spoke.Seven
open Harborth.ParallelSmallOdd Harborth.ResidueDouble Finset Polynomial Highest Coupled Extract NoPole
noncomputable section
variable {K : Type} [Field K] {d h n m l : ℕ} {A B : MatrixU K 3 d h}
set_option maxHeartbeats 1700000

lemma interp {v : Fin (n+1) → K} (hv : Function.Injective v) (g : K → K) :
    Deg n (fun u => ∑ i, (Lagrange.basis univ v i).eval u * g (v i)) := by
  apply Deg.sum; intro i
  simp_rw [mul_comm _ (g _)]
  exact Deg.scale _ ⟨_,by simp [Lagrange.natDegree_basis hv.injOn (mem_univ i)],fun _ => rfl⟩

lemma weaken {f : K → K} (e : Deg n f) (le : n ≤ m) : Deg m f :=
  let ⟨p,hp,eq⟩ := e; ⟨p,hp.trans le,eq⟩

lemma reduced_deg {v : Fin l → K} (hv : Function.Injective v)
    {φ : K →+* Fr K} (fix : ∀ i, φ (v i) = cst K (v i))
    {f g : K → K} {z : Fr K} (hf : Deg n f) (hg : Deg m g)
    (le : n ≤ m) (lt : m < l) (red : ∀ i, Red (z * φ (f (v i))) (g (v i))) : Deg n g := by
  let t := Fin.castLE (show n+1 ≤ l by omega)
  let w := v ∘ t
  have hw : Function.Injective w := hv.comp (Fin.castLE_injective _)
  have fw (i) : φ (w i) = cst K (w i) := fix _
  let L := Lagrange.basis univ w
  have e := interp hw g
  apply e.eq
  intro u
  apply sub_eq_zero.mp
  refine ((weaken e le).sub hg).zero hv (by simp; omega) ?_ u
  intro j
  apply sub_eq_zero.mpr
  refine FiveConvex.unique_red ?_ (red j)
  rw [hf.recover hw,map_sum,mul_sum]
  apply Red.sum
  intro i
  have same : φ ((L i).eval (v j)) = cst K ((L i).eval (v j)) := by
    simp only [L,Lagrange.basis,Lagrange.basisDivisor,eval_prod,eval_mul,eval_C,
      eval_sub,eval_X,map_prod,map_mul,map_inv₀,map_sub,fix,fw]
  rw [map_mul,mul_left_comm,same]
  exact (Red.const _).mul (red (t i))

lemma top_degrees (act : Active 2 B) :
    (∀ v, Deg (d+2) (fun u => top B u v)) ∧ (∀ u, Deg (d-3) (top B u)) := by
  constructor
  · intro v
    apply Deg.sum; intro p; apply Deg.sum; intro q
    by_cases hp : ey p = 5
    · by_cases z : B p q = 0
      · exact ⟨0,by simp,by simp [z]⟩
      have := act p q z
      refine ⟨C (B p q * v^fx q)*X^fx p,(natDegree_C_mul_le _ _).trans ?_,?_⟩
      · rw [natDegree_X_pow]; unfold fx; unfold ey at hp; omega
      · intro u; simp only [hp,if_true,eval_mul,eval_C,eval_pow,eval_X]; ring
    · exact ⟨0,by simp,by simp [hp]⟩
  · intro u
    unfold top
    apply Deg.sum; intro p; apply Deg.sum; intro q
    by_cases hp : ey p = 5
    · by_cases z : B p q = 0
      · exact ⟨0,by simp,by simp [z]⟩
      refine ⟨C (B p q * u^fx p)*X^fx q,(natDegree_C_mul_le _ _).trans ?_,?_⟩
      · have := act p q z
        have := q.hk
        rw [natDegree_X_pow]; unfold fx; unfold ey at hp; omega
      · intro v; simp only [hp,if_true,eval_mul,eval_C,eval_pow,eval_X]
    · exact ⟨0,by simp,by simp [hp]⟩

variable {G : Grid K 7 (2*d)} {φ : K →+* Fr K} {c : Fr K}
lemma root_red (hs : ∀ i, G.s i ≠ 0)
    (fs : ∀ i, φ (G.s i) = (δ K * cst K (G.s i))⁻¹)
    {u : K} (eu : φ u = cst K u) :
    Red (δ K ^ 7 * cst K (∏ i, G.s i) * φ (roots G u)) 1 := by
  have eq : δ K ^ 7 = ∏ _i : Fin 7, δ K := by simp
  rw [eq,map_prod,roots,map_prod,← prod_mul_distrib,← prod_mul_distrib,
    show (1:K) = ∏ _i : Fin 7, (1:K) by simp]
  apply Red.prod
  intro i _
  have ne := mul_ne_zero (δ_ne (K:=K)) ((map_ne_zero_iff _ (cst K).injective).mpr (hs i))
  rw [map_add,fs,eu,mul_add,mul_inv_cancel₀ ne]
  simpa using (((Red.var.mul (Red.const (G.s i))).mul (Red.const u)).add Red.one)


lemma lower_degree {f : K → K → K} (hd : 5 ≤ d) (h : ∀ u, Deg (d-3) (f u))
    (nodes : ∀ j, Deg (d-2) (fun u => f u (G.t j))) (v : K) :
    Deg (d-2) (fun u => f u v) := by
  let t := Fin.castLE (show d-3+1 ≤ 2*d by omega)
  let w := G.t ∘ t
  have hw : Function.Injective w := G.ht.comp (Fin.castLE_injective _)
  exact (Deg.sum (F:=fun i u => (Lagrange.basis univ w i).eval v * f u (w i))
    (fun i => (nodes (t i)).scale _)).eq fun u => ((h u).recover hw v).symm

variable [CharP K 2] [Infinite K]

omit [Infinite K] in
lemma scaled (hs : ∀ i, G.s i ≠ 0)
    (fs : ∀ i, φ (G.s i) = (δ K * cst K (G.s i))⁻¹) (ft : ∀ i, φ (G.t i) = cst K (G.t i))
    (act : Active 2 A)
    (red : ∀ p q, Red (c * φ (A p q) * scale K p * scale K q) (B p q))
    {E : K → K → K} (fac : ∀ u v, raw A u v = roots G u * (u+v) * E u v)
    (j k : Fin (2*d)) :
    Red ((c / (δ K ^ 8 * cst K (∏ i, G.s i))) *
      φ ((G.t j)^2 * (G.t j + G.t k) * E (G.t j) (G.t k))) (top B (G.t j) (G.t k)) := by
  have r := (top_red act red (ft j) (ft k)).div (root_red hs fs (ft j)) one_ne_zero
  rw [div_one,fac,map_mul,map_mul] at r
  convert r using 1
  rw [map_mul,map_mul,map_pow,ft]
  have ne : φ (roots G (G.t j)) ≠ 0 := (map_ne_zero_iff _ φ.injective).mpr (roots_ne (by rintro ⟨i,e⟩; exact G.diff i j e))
  ring_nf
  rw [mul_inv_cancel_right₀ ne]

lemma top_cap (hd : 5 ≤ d) (hs : ∀ i, G.s i ≠ 0) (ht : ∀ j, G.t j ≠ 0)
    (fs : ∀ i, φ (G.s i) = (δ K * cst K (G.s i))⁻¹) (ft : ∀ i, φ (G.t i) = cst K (G.t i))
    (act : Active 2 A) (act' : Active 2 B) (inc : Incidence G A 2)
    (red : ∀ p q, Red (c * φ (A p q) * scale K p * scale K q) (B p q)) (v : K) :
    Deg (d-2) (fun u => top B u v) := by
  obtain ⟨left,right,row,diag⟩ := incidence_raw (by omega) ht act inc
  obtain ⟨E,le,_,fac⟩ := factor hd left right row diag
  obtain ⟨du,dv⟩ := top_degrees act'
  refine lower_degree (G:=G) hd dv (fun j => ?_) v
  have lin : Deg 1 (fun u => u+G.t j) := ⟨X+C (G.t j),by simp,by simp⟩
  have sq : Deg 2 (fun u : K => u^2) := ⟨X^2,by simp,by simp⟩
  have e := (sq.mul lin).mul (le (G.t j))
  rw [show 2+1+(d-5)=d-2 by omega] at e
  exact reduced_deg G.ht ft e (du _) (by omega) (by omega)
    (fun i => scaled hs fs ft act red fac i j)

#print axioms top_cap
end
end Harborth.BasePaper.Spoke.Seven
