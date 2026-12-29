import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic
namespace Harborth.ResidueDouble
open Polynomial
noncomputable section
variable {K : Type} [Field K] {n m : ℕ} {f g : K → K}
def Deg (n : ℕ) (f : K → K) := ∃ p : K[X], p.natDegree ≤ n ∧ ∀ t, p.eval t = f t

theorem Deg.eq {g : K → K} (hf : Deg n f) (h : ∀ t, f t = g t) : Deg n g :=
  funext h ▸ hf

theorem Deg.mul (hf : Deg n f) (hg : Deg m g) : Deg (n+m) (fun t => f t * g t) := by
  obtain ⟨p,hp,h⟩ := hf
  obtain ⟨q,hq,i⟩ := hg
  exact ⟨p*q,natDegree_mul_le.trans (Nat.add_le_add hp hq),fun t => by rw [eval_mul,h,i]⟩

theorem Deg.scale (a : K) (hf : Deg n f) : Deg n (fun t => a * f t) := by
  obtain ⟨p,hp,h⟩ := hf
  exact ⟨C a*p,(natDegree_C_mul_le _ _).trans hp,fun t => by rw [eval_mul,eval_C,h]⟩

theorem Deg.shift (a : K) (hf : Deg n f) : Deg n (fun t => f (t+a)) := by
  obtain ⟨p,hp,h⟩ := hf
  exact ⟨p.comp (X+C a),by simpa [natDegree_comp] using hp,fun t => by simp [h]⟩

theorem Deg.sum {I : Type} [Fintype I] {F : I → K → K} (h : ∀ i, Deg n (F i)) :
    Deg n (fun t => ∑ i, F i t) := by
  unfold Deg at h
  choose p hp he using h
  exact ⟨∑ i, p i,natDegree_sum_le_of_forall_le _ _ (fun i _ => hp i),
    fun t => by simp [eval_finsetSum, he]⟩

theorem Deg.zero {I : Type} [Fintype I] {v : I → K} (hf : Deg n f)
    (hv : Function.Injective v) (hn : n < Fintype.card I) (h : ∀ i, f (v i) = 0) (t : K) :
    f t = 0 := by
  obtain ⟨p,hp,e⟩ := hf
  rw [← e,eq_zero_of_natDegree_lt_card_of_eval_eq_zero p hv
    (fun i => (e _).trans (h i)) (lt_of_le_of_lt hp hn), eval_zero]

theorem Deg.recover (hf : Deg n f) {v : Fin (n+1) → K} (hv : Function.Injective v) (x : K) :
    f x = ∑ i, (Lagrange.basis Finset.univ v i).eval x * f (v i) := by
  obtain ⟨p,hp,h⟩ := hf
  have he := Lagrange.eq_interpolate (s:=Finset.univ) (f:=p) hv.injOn
    ((degree_le_natDegree (p:=p)).trans_lt (by simp only [Finset.card_univ, Fintype.card_fin]; exact_mod_cast Nat.lt_succ_of_le hp))
  have he' := congrArg (eval x) he
  simpa only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,h,mul_comm] using he'

variable [Infinite K]
omit [Field K] in
theorem samples (n : ℕ) (s : Set K) (hs : s.Finite) :
    ∃ v : Fin (n+1) → K, Function.Injective v ∧ ∀ i, v i ∉ s := by
  let _ : Infinite (↥sᶜ) := hs.infinite_compl.to_subtype
  let e := Infinite.natEmbedding (↥sᶜ)
  exact ⟨fun i => (e i.val).val,fun _ _ h => Fin.ext (e.injective (Subtype.ext h)),
    fun i => (e i.val).property⟩

theorem Deg.extend (hf : Deg n f) (hg : Deg m g) (s : Set K) (hs : s.Finite)
    (h : ∀ t, t ∉ s → f t = g t) (t : K) : f t = g t := by
  obtain ⟨p,_,e⟩ := hf
  obtain ⟨q,_,i⟩ := hg
  have eq : p = q := eq_of_infinite_eval_eq _ _ (hs.infinite_compl.mono
    (fun x hx => by change p.eval x = q.eval x; rw [e,i,h x hx]))
  rw [← e, ← i, eq]

theorem Deg.diag {F : K → K → K} (h : ∀ y, Deg n (fun x => F x y))
    (k : ∀ x, Deg m (F x)) : Deg (n+m) (fun t => F t t) := by
  obtain ⟨v,hv,_⟩ := samples n (∅ : Set K) Set.finite_empty
  refine Deg.eq (Deg.sum (F:=fun i t => (Lagrange.basis Finset.univ v i).eval t * F (v i) t)
    (fun i => Deg.mul ?_ (k _))) (fun t => ((h t).recover hv t).symm)
  exact ⟨_,by simp [Lagrange.natDegree_basis hv.injOn (Finset.mem_univ i)],fun _ => rfl⟩

