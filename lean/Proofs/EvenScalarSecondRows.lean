import EvenScalarCOne
import EvenStageChain
namespace Harborth.EvenScalar.Grid
open Harborth.Paper1 Harborth.Paper2 Harborth.EvenStage
noncomputable section
variable {K : Type} [Field K] {a d i : ℕ} {J : Coeff K}
variable (G : Grid K (2*a) (2*d))
theorem Q₂_eq (s : StageCaps a d i J) (p q e h : ℕ) :
    Q₂ d J p q e h = ∑ r ∈ Finset.range (q+1), Q d J (p+1+r) (q-r) e h := by
  let f (r : ℕ) := if r ≤ q then Q d J (p+1+r) (q-r) e h else 0
  trans ∑ r ∈ Finset.range (q+d+3), f r
  · change (∑ r ∈ Finset.range (d+2), f r) = _
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro r _ nr
    simp only [Finset.mem_range] at nr
    unfold f
    split
    · by_contra nz; have := Q_caps s nz; omega
    rfl
  rw [← Finset.sum_subset (s₁ := Finset.range (q+1))
    (Finset.range_mono (show q+1 ≤ q+d+3 by omega)) (f := f) (by
      intro r _ nr; simp only [Finset.mem_range] at nr; simp [f,show ¬r ≤ q by omega])]
  apply Finset.sum_congr rfl
  intro r hr; simp only [Finset.mem_range] at hr; simp [f,show r ≤ q by omega]

theorem nextRows_eq (s : StageCaps a d i J) (b : Fin (2*a)) (p q : ℕ) :
    G.nextRows J b p q = ∑ e : Fin (a+2), ∑ h : Fin (a+2),
      Q₂ d J p q e h * (G.s b^e.val * G.s b^h.val) := by
  simp only [nextRows,quotient,onQ,Q₂_eq s,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun e _ => Finset.sum_comm

variable {G} [CharP K 2] {φ : Mask K (2*a) (2*d)}
variable (T : Fin (2*a) → Tournament (Fin (2*d)))

theorem second_rows (hd : 3 ≤ d) (ind : G.Independent) (bin : Binary φ)
    (s : StageCaps a d i J) (t : G.RowAlt J)
    (c : G.StageC φ (G.P₁ J)
      (EvenStage.Z T G.s G.u (fun r => EvenStage.Tri.value
        (pad (G.nextRows J) r : EvenStage.Tri K (2*d)))))
    (sq : S a d (Q₂ d J) (EvenStage.Z T G.s G.u (fun r => EvenStage.Tri.value
        (pad (G.nextRows J) r : EvenStage.Tri K (2*d)))) = G.W φ (Q₂ d J) (G.P₁ J)) :
    ∃ F : Fin (2*a) → BivPoly K (d-1) (d-2),
      (∀ b u v, EvenStage.Tri.value (pad (G.nextRows J) b : EvenStage.Tri K (2*d)) u v =
        (u+v) * evalBiv (F b) u v) ∧
      G.StageC φ (P₂ a d J) (EvenStage.Z T G.s G.u (fun b => evalBiv (F b))) := by
  let f : Fin (2*a) → EvenStage.Tri K (2*d) := pad (G.nextRows J)
  have sy (r) : EvenStage.Tri.Sym (f r) := fun p q => (t.support s).symm r p q
  have bd (r) : EvenStage.Tri.Bound (f r) := by
    intro p q nz
    have := (t.support s).cap r p q nz
    omega
  have wid (r) : EvenStage.Tri.Width (d-1+1) (f r) := by
    intro p q nz
    have := (t.support s).cap r p q nz
    omega
  have diag (p : ℕ) (hp : p < d) (n : ℕ) (hn : n < 2*a) :
      EvenStage.Z T G.s G.u (fun r => EvenStage.Tri.value (f r)) p p n = 0 := by
    have h := c p hp.le p hp (n-a) (by omega) (min n a) (by omega)
    rw [show n-a+min n a = n by omega,CharTwo.add_self_eq_zero] at h
    exact h
  have col : EvenStage.Tri.Independent G.u := by
    intro j
    obtain ⟨D,_,h⟩ := ind (fun _ => 0) (fun r => if j = r then 1 else 0)
    exact ⟨D,h⟩
  have di := EvenStage.Tri.all_rows G.hs G.hu (by omega) col T sy bd diag
  choose g _ _ w div using EvenStage.Tri.next_quotient G.hs G.hu (by omega) col T sy bd wid diag
  choose F eq using fun r => EvenStage.Tri.truncate (by omega) (w r)
  have link (r u v) : EvenStage.Tri.value (f r) u v = (u+v)*evalBiv (F r) u v := by
    rw [eq]; exact div r u v
  have top (p q e h : ℕ) (nz : Q₂ d J p q e h ≠ 0) : p ≤ d := by
    obtain ⟨r,_,z⟩ := Q_nonzero nz; have := Q_caps s z; omega
  have raw : rawS G.s G.u (liftedRow T G.u (fun b => evalBiv (F b))) =
      G.horizontal φ (part a d J (d+1)) 0 := by
    rw [← G.W_two φ s hd,← sq,← S_raw T _ link]
    symm
    exact S_tri T hd top sy bd
      (fun r => EvenStage.Tri.diagonal_coeff G.hu (sy r) (T r) (di r))
      (fun r p q => G.nextRows_eq s r p q)
  refine ⟨F,link,?_⟩
  intro p hp q hq k hk l hl
  have z := stage_C ind bin _ _ T _ raw p hp q hq k hk l hl
  rwa [G.projected_two _ p hp,G.projected_two _ q hq.le] at z

#print axioms second_rows
end
end Harborth.EvenScalar.Grid
