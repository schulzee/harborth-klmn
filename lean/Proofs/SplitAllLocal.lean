import SplitAllDivision

/-! General odd number of rows in the local diagonal and quotient detectors. -/
namespace Harborth.EvenStage.BundleAll.Vertical
open Harborth.BasePaper.Spoke Harborth.BasePaper.Spoke.Seven 
open Harborth.Paper1 Harborth.Paper2 Finset Harborth.ResidueDouble Harborth.BasePaper.Spoke.Extract
open OrderOne.Shift
noncomputable section
variable {K : Type} [Field K] {a d m n i : ℕ} {B : Array4 K m n}
set_option maxHeartbeats 2000000

lemma restrict_value {f : Tri K m} (b : ∀ i j, f i j ≠ 0 → i.val < n ∧ j.val < n)
    (s y : K) : Tri.value (extendTri n f) s y = Tri.value f s y := by
  rcases le_total m n with h|h
  · exact ext_value h f s y
  rw [← ext_value h (extendTri n f)]
  congr 1
  funext i j
  by_cases z : f i j = 0
  · simp [extendTri,z]
  obtain ⟨hi,hj⟩ := b i j z
  simp [extendTri,hi,hj]

lemma row_poly (c : Cap a d i B) (sy : Symm B) (s : K) :
    ∃ Q : Tri K (2*d), Tri.Sym Q ∧ Tri.Width d Q ∧ ∀ u v, value B u s v s = Tri.value Q u v := by
  let T : Tri K (m+1) := fun f g => ∑ e, ∑ h, B f g e h * s^e.val * s^h.val
  have st : Tri.Sym T := by
    intro f g
    unfold T
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [sy]; ring
  have bound (f g) (ne : T f g ≠ 0) : f.val < d ∧ g.val < d := by
    obtain ⟨e,_,nz⟩ := exists_ne_zero_of_sum_ne_zero ne
    obtain ⟨h,_,nz⟩ := exists_ne_zero_of_sum_ne_zero nz
    have cp := c f g e h (left_ne_zero_of_mul (left_ne_zero_of_mul nz))
    omega
  refine ⟨extendTri (2*d) T,ext_sym st,?_,?_⟩
  · intro f g ne
    unfold extendTri at ne
    split at ne
    · exact bound _ _ ne
    contradiction
  intro u v
  rw [restrict_value (f:=T) (n:=2*d) (by intro f g ne; have := bound f g ne; omega)]
  simp only [value,OrderOne.Shift.val,Tri.value,T,sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by ring

lemma row_degree (c : Cap a d i B) (u : K) : Deg (2*a) (fun s => value B u s u s) := by
  unfold value OrderOne.Shift.val
  apply Deg.sum; intro f; apply Deg.sum; intro g; apply Deg.sum; intro e; apply Deg.sum; intro h
  by_cases z : B f g e h = 0
  · exact ⟨0,by simp,by simp [z]⟩
  have cp := (c f g e h z).2.2.1
  refine ⟨Polynomial.C (B f g e h * u ^ f.val * u ^ g.val) *
    Polynomial.X ^ (e.val + h.val),(Polynomial.natDegree_C_mul_le _ _).trans
      (by rw [Polynomial.natDegree_X_pow]; omega),?_⟩
  intro s
  simp only [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,
    Polynomial.eval_X,pow_add]
  ring

private def ord (n : ℕ) : Tournament (Fin n) where
  adj p q := if p < q then 1 else 0
  irrefl _ := by simp
  complete p q ne := by
    rcases lt_or_gt_of_ne ne with t|t <;> simp [t,t.asymm]

lemma zero_coeff [CharP K 2] [Infinite K]
    (sy : Symm B) (z : ∀ u s, value B u s u s = 0) : ∀ p k, B p p k k = 0 := by
  let x (r : ℕ) (j : Fin r) := Infinite.natEmbedding K j.val
  have h₁ : Function.Injective (x (m+1)) := (Infinite.natEmbedding K).injective.comp Fin.val_injective
  have h₂ : Function.Injective (x (n+1)) := (Infinite.natEmbedding K).injective.comp Fin.val_injective
  intro p k
  refine Tri.diagonal_coeff h₁ (f:=fun i j => B i j k k)
    (fun i j => sy i j k k) (ord _) ?_ p
  intro u
  change traceCol B u k k = 0
  refine Tri.diagonal_coeff h₂ (trace_sym sy u) (ord _) ?_ k
  intro s
  rw [trace_val,← z u s]
  simp only [Harborth.BasePaper.Spoke.Extract.val,value,OrderOne.Shift.val]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
    sum_congr rfl fun _ _ => by ring

variable [CharP K 2]
lemma shift_axis (D : Data K (2*a+1) (2*d)) (J : Func K) (k l : ℕ)
    (zero : ∀ p q : ℕ, p+2 ≤ d → q+2 ≤ d →
      D.quad D.lift (fun u s v y => (u+v) * J u s v y * u^p * v^q * s^k * y^l) = 0)
    (p q : ℕ) (hp : p < d) (hq : q < d) :
    D.quad D.lift (fun u s v y => J u s v y * s^k * y^l * (u^p * v^q + u^q * v^p)) = 0 := by
  let F (a b : ℕ) := D.quad D.lift (fun u s v y => J u s v y * s^k * y^l * (u^a * v^b))
  have step (a b : ℕ) (ha : a+2 ≤ d) (hb : b+2 ≤ d) : F (a+1) b = F a (b+1) := by
    rw [← sub_eq_zero,CharTwo.sub_eq_add,← zero a b ha hb]
    unfold F
    rw [← map_add]
    congr 1
    funext u s v y
    simp only [Pi.add_apply,pow_succ]
    ring
  have move (m a b : ℕ) (ha : a+m < d) (hb : b+m < d) : F (a+m) b = F a (b+m) := by
    induction m generalizing b with
    | zero => rfl
    | succ m ih =>
      rw [← Nat.add_assoc,step (a+m) b (by omega) (by omega),ih (b+1) (by omega) (by omega),
        show b+1+m = b+(m+1) by omega]
  have e : F p q = F q p := by
    rcases le_total p q with h|h
    · simpa only [show p+(q-p) = q by omega] using (move (q-p) p p (by omega) (by omega)).symm
    · simpa only [show q+(p-q) = p by omega] using move (p-q) q q (by omega) (by omega)
  rw [← sub_self (F q p),CharTwo.sub_eq_add]
  conv_rhs => lhs; rw [← e]
  unfold F
  rw [← map_add]
  congr 1
  funext u s v y
  simp only [Pi.add_apply,mul_add]

theorem local_zero [Infinite K] (D : Data K (2*a+1) (2*d)) (adj : Adjacency D.matrix)
    (ind : D.JointIndependent) (hd : 3 ≤ d) (J : Func K)
    (tr : ∀ i, ∃ Q : Tri K (2*d), Tri.Sym Q ∧ Tri.Width d Q ∧
      ∀ u v, J u (D.x i) v (D.x i) = Tri.value Q u v)
    (alt : ∀ u s, J u s u s = 0) (row : D.RowTrace (a:=a) adj J)
    (zero : ∀ p q k l : ℕ, p+2 ≤ d → q+2 ≤ d → k ≤ a → l ≤ a →
      D.quad D.lift (fun u s v y => (u+v) * J u s v y * u^p * v^q * s^k * y^l) = 0) :
    ∀ i u v, J u (D.x i) v (D.x i) = 0 := by
  choose Q sym cap val using tr
  have div (i) : Tri.Quot (2*d) (d-1) (Tri.value (Q i)) := by
    apply Tri.divide (sym i) (width_bound (cap i))
    · rw [show d-1+1=d by omega]
      exact cap i
    · exact Tri.diagonal_coeff D.hu (sym i) (D.tournaments adj i)
        (fun v => (val i v v).symm.trans (alt v _))
  choose G sg bg wg fac using div
  let T := D.tournaments adj
  have z (i) (p q : ℕ) (hp : p < d) (hq : q < d) :
      response (T i) D.u (Tri.value (G i)) p q = 0 := by
    apply OddTwo.Late.separate_axis D T (fun i => Tri.value (G i)) p q _ i
    intro t ht
    let k := min t a
    let l := t-k
    have hk : k ≤ a := min_le_right _ _
    have hl : l ≤ a := by unfold l k; omega
    rw [show t=k+l by unfold l k; omega, row (fun i => Tri.value (G i))
      (fun j x y => by rw [val,fac,CharTwo.sub_eq_add]) p q k l hp.le hq hk hl]
    exact shift_axis D J k l (fun a b ha hb => zero a b k l ha hb hk hl) p q hp hq
  intro i u v
  have gz : G i = 0 := by
    apply quotient_zero D.hu (joint_columns ind) (T i) (sg i) (wg i) (by omega)
    intro p q hp hq
    rw [← z i p q (by omega) (by omega)]
    simp only [SixColumn.evenResponse,SixColumn.response,SixColumn.MM,SixColumn.M,
      SixColumn.wt,entry,response,mul_sum,sum_mul,lagWt_eq_lagrangeWeight,CharTwo.sub_eq_add]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [val,fac,gz]
  simp [Tri.value]

#print axioms local_zero
#print axioms zero_coeff
end
end Harborth.EvenStage.BundleAll.Vertical
