import SixColumnProof
import EvenStagePath
namespace Harborth.SixColumn
open Harborth.EvenStage
noncomputable section
variable {K : Type} [Field K] {n a : ℕ}

abbrev Six (a : ℕ) := Atom a 3 2

def grid (W : Nodes K n) (J : Coeff K a 3 2) : Grid n K :=
  fun r t i j => EvenStage.eval J (W.u i) (W.s r) (W.u j) (W.s t)

lemma picks {u : Fin n → K} (hu : Function.Injective u) (p : ℕ) :
    ∃ v : Fin n → K, ∀ k < n, ∑ i, v i * u i ^ k = if k=p then 1 else 0 := by
  let F : (Fin n → K) →ₗ[K] (Fin n → K) :=
    { toFun := fun v k => ∑ i, v i * u i ^ k.val
      map_add' := by intros; ext; simp [add_mul,Finset.sum_add_distrib]
      map_smul' := by intros; ext; simp [Finset.mul_sum,mul_assoc] }
  have inj : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro v hv
    exact Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hu (fun i => congrFun hv i)
  obtain ⟨v,hv⟩ := (LinearMap.injective_iff_surjective.mp inj)
    (fun k => if k.val=p then 1 else 0)
  exact ⟨v,fun k hk => congrFun hv ⟨k,hk⟩⟩

lemma pick_step {ι : Type} [Fintype ι] {u : Fin n → K} (hu : Function.Injective u)
    (p : ℕ) (f g : ι → ℕ) (hf : ∀ i, f i < n) (hg : ∀ i, g i < n)
    (A B : ι → K) (z : ∀ i, (∑ x, (A x * u i ^ f x - B x * u i ^ g x)) = 0) :
    (∑ x, ((if f x=p then A x else 0) - (if g x=p then B x else 0))) = 0 := by
  obtain ⟨v,hv⟩ := picks hu p
  have e : (∑ i, v i * ∑ x, (A x * u i ^ f x - B x * u i ^ g x)) = 0 := by simp [z]
  simp only [Finset.mul_sum] at e
  rw [Finset.sum_comm] at e
  refine Eq.trans ?_ e
  apply Finset.sum_congr rfl
  intro x _
  have ee : (∑ i, v i * (A x * u i ^ f x - B x * u i ^ g x)) =
      A x * (∑ i, v i * u i ^ f x) - B x * ∑ i, v i * u i ^ g x := by
    simp only [Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [ee,hv _ (hf x),hv _ (hg x)]
  simp [mul_ite]

lemma grid_inj (W : Nodes K n) (hn : n=2*a+1) (ha : 4 ≤ a)
    {J : Coeff K a 3 2} (h : grid W J = 0) : J = 0 := by
  funext y
  let f := fun x : Six a => x.val.1.1.val
  let g := fun x : Six a => x.val.2.1.val
  let e := fun x : Six a => x.val.1.2.val
  let b := fun x : Six a => x.val.2.2.val
  have hf (x) : f x < 6 := by unfold f; omega
  have hg (x) : g x < 6 := by unfold g; omega
  have he (x) : e x < n := by unfold e; omega
  have hb (x) : b x < n := by unfold b; omega
  let sel := fun (p : Six a → ℕ) (x : Six a) => if p x=p y then (1:K) else 0
  have z1 (r t j) := pick_step W.hu (f y) f g hf hg
    (fun x => J x * W.u j ^ g x * W.s r ^ e x * W.s t ^ b x)
    (fun x => J x * W.u j ^ f x * W.s r ^ b x * W.s t ^ e x) (by
      intro i
      have z : EvenStage.eval J (W.u i) (W.s r) (W.u j) (W.s t) = 0 :=
        congrFun (congrFun (congrFun (congrFun h r) t) i) j
      rw [← z]; unfold EvenStage.eval
      exact Finset.sum_congr rfl fun x _ => by simp only [alt,term,f,g,e,b]; ring)
  have z2 (r t) := pick_step W.hu (g y) g f hg hf
    (fun x => J x * sel f x * W.s r ^ e x * W.s t ^ b x)
    (fun x => J x * (if g x=f y then 1 else 0) * W.s r ^ b x * W.s t ^ e x) (by
      intro j; convert z1 r t j using 1
      apply Finset.sum_congr rfl; intro x _
      simp only [sel,mul_ite,ite_mul,mul_one,mul_zero,zero_mul]; split_ifs <;> ring)
  have z3 (t) := pick_step W.hs (e y) e b he hb
    (fun x => J x * sel f x * sel g x * W.s t ^ b x)
    (fun x => J x * (if g x=f y then 1 else 0) * (if f x=g y then 1 else 0) * W.s t ^ e x) (by
      intro r; convert z2 r t using 1
      apply Finset.sum_congr rfl; intro x _
      simp only [sel,mul_ite,ite_mul,mul_one,mul_zero,zero_mul]; split_ifs <;> ring)
  have z4 := pick_step W.hs (b y) b e hb he
    (fun x => J x * sel f x * sel g x * sel e x)
    (fun x => J x * (if g x=f y then 1 else 0) * (if f x=g y then 1 else 0) *
      (if b x=e y then 1 else 0)) (by
      intro t; convert z3 t using 1
      apply Finset.sum_congr rfl; intro x _
      simp only [sel,mul_ite,ite_mul,mul_one,mul_zero,zero_mul])
  have order (x : Six a) : f x < g x ∨ (f x = g x ∧ e x < b x) := by
    have o := x.property.1; unfold f g e b; omega
  rw [Finset.sum_eq_single y] at z4
  · have o := order y
    simp only [sel,if_true,mul_one] at z4
    split_ifs at z4 <;> first | omega | simpa using z4
  · intro x _ ne
    have dis : ¬ (f x = f y ∧ g x = g y ∧ e x = e y ∧ b x = b y) := by
      rintro ⟨u,v,r,t⟩
      exact ne (Subtype.ext (Prod.ext (Prod.ext (Fin.ext u) (Fin.ext r)) (Prod.ext (Fin.ext v) (Fin.ext t))))
    have ox := order x
    have oy := order y
    unfold sel
    split_ifs <;> first | omega | simp
  · simp
end
end Harborth.SixColumn
