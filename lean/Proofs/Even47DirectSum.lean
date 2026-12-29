import Even47Recovery
import Even47BandAttach
namespace Harborth.Even47.Ordered
open Polynomial Finset Harborth.Even47.Path Limits
noncomputable section
variable {a d : ℕ} {D : B1 a d}

theorem original_zero {k : Type} [Field k] {n j : ℕ}
    {f : Fin (n-j) → Fin n → k} {Q : Polynomial k[X]} (e : bi f = (X+C X)*Q)
    (cut : ∀ i (t : Fin n), n ≤ t.val+3 → f i t = 0)
    (z : ∀ b : Fin (n-4), ∀ i : Fin (n-j), (Q.coeff b.val).coeff i.val = 0) :
    f = 0 := by
  have h : Q = 0 := by
    ext b i
    by_cases hb : b < n-4
    · by_cases hi : i < n-j
      · simpa using z ⟨b,hb⟩ ⟨i,hi⟩
      · simp [target_bound e b i (by omega)]
    · simp [source_bound e cut b (by omega)]
  apply bi_injective
  rw [e,h,mul_zero]
  simp [bi]

theorem band_zero (ha : 0 < a) (f : Strips D) (z : ∀ i, bandCoef ha f i = 0) : f = 0 := by
  funext c
  apply Prod.ext
  · apply Subtype.ext
    funext x
    obtain ⟨⟨h,m⟩,t⟩ := x
    have e := original_zero (col_dvd ha (f c).1 m).choose_spec
      (fun i t ht => trim_degree (f c).1.property (i,m) t ht)
      (fun b i => z ⟨c,.inl (m,b,i)⟩)
    exact congrFun (congrFun e h) t
  · apply Subtype.ext
    funext x
    obtain ⟨⟨h,m⟩,t⟩ := x
    have e := original_zero (row_dvd ha (f c).2 h).choose_spec
      (fun i t ht => trim_degree (f c).2.property (h,i) t ht)
      (fun b i => z ⟨c,.inr (h,b,i)⟩)
    exact congrFun (congrFun e m) t

theorem direct (ha : 0 < a) (f : Domain D) (z : polynomial ha f = 0) : f = 0 := by
  have h (i : Index a d) : idxCoef ha f i = 0 := by rw [← recover_index,z,map_zero]
  exact Prod.ext (funext fun i => h (.inl i)) (Prod.ext
    (band_zero ha f.2.1 (fun i => h (.inr (.inl i))))
    (band_zero ha f.2.2 (fun i => h (.inr (.inr i)))))

theorem injective_of_alt (aa : 2 ≤ a) (dd : 2 ≤ d)
    (alt : AlternatingKernel D (by omega)) : Function.Injective (evaluation D) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro f hf
  exact direct (by omega) f (kernel_zero aa dd alt (poly_mem _ f) (vanish_poly _ f hf))

#print axioms direct
#print axioms injective_of_alt
end
end Harborth.Even47.Ordered
