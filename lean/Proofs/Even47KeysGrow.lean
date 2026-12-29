import Even47KeysEnlarge
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i m c p q e g h : ℕ} {D : B1 a d} {J Q : Slot a d}
set_option maxHeartbeats 1300000

def cm (Q : Slot a d) (p : ℕ) : Grid3 a d :=
  fun r b t => ∑ k, weight u k * u k ^ p * Q k r b t

def tightC (a d c p : ℕ) (z : Powers) :=
  z.u+p+2 ≤ 2*d ∨ (z.s < a ∧ z.v+c+5 ≤ d ∧ z.y+c+5 ≤ a)

theorem tight_mem (hq : Shape i Q) (hc : 0 < c) (hp : p+c=d) :
    Q ∈ spanOf (tightC a d c p) := by
  rw [← restore hq.box]
  apply Submodule.sum_mem; intro z _
  by_cases hz : decode a d z Q = 0
  · rw [hz,zero_smul]; exact Submodule.zero_mem _
  apply Submodule.smul_mem; apply mon_mem
  by_cases h : z.u+p+2 ≤ 2*d
  · exact Or.inl h
  obtain ⟨x,_,_,_,w⟩ := (hq.caps z.u z.v).high (s:=z.s) (y:=z.y) hz
    (by decide : 0 < 1) (by omega)
  have := w.aCap
  have := w.bCap
  have := w.gCap
  right;omega

theorem ht_mult {n l b : ℕ} (V : Grid3 a d) (hq : Q ∈ spanOf (tightC a d c p))
    (prev : ∀ e g h, e < a → g < d+b → h < a+b → ht D V e g h = 0)
    (hb : b < c) (hn : n ≤ b+1) (hl : l ≤ b+2) :
    Limits.horizontal D (fun r k t => (s r+s t) * V r k t * cm Q p r k t *
      u k ^ (2*n) * s t ^ (2*l)) = 0 := by
  induction hq using Submodule.span_induction with
  | mem _ hz =>
    obtain ⟨z,hz,rfl⟩ := hz
    have eq : Limits.horizontal D (fun r k t => (s r+s t) * V r k t *
        cm (mono z) p r k t * u k ^ (2*n) * s t ^ (2*l)) =
        (∑ k, weight (u (a:=a) (d:=d)) k * u k ^ (z.u+p)) *
          ht D V z.s (z.v+2*n) (z.y+2*l) := by
      simp only [ht,Limits.horizontal,cm,mono,mul_sum,pow_add]
      simp only [sum_mul,mul_sum]
      apply sum_congr rfl; intro r _
      apply sum_congr rfl; intro t _
      apply sum_congr rfl; intro b _
      apply sum_congr rfl;intro k _;ring
    rw [eq]
    rcases hz with h|h
    · rw [free u_injective h,zero_mul]
    · rw [prev _ _ _ h.1 (by omega) (by omega),mul_zero]
  | zero => simp [cm,Limits.horizontal]
  | add X Y _ _ hX hY =>
    simp only [cm,Pi.add_apply,mul_add,add_mul,sum_add_distrib,Limits.horizontal] at *
    rw [hX,hY,zero_add]
  | smul x X _ hX =>
    rw [← mul_zero x,← hX]
    simp only [cm,Pi.smul_apply,smul_eq_mul,Limits.horizontal,mul_sum,sum_mul]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem grow (ha : 0 < a) (hd : 0 < d) (hq : Shape i Q)
    (hc : 0 < c) (hp : p+c=d)
    (base : ∀ e g h, e < a → g < d → h < a → ht D (cm Q p) e g h = 0)
    (b : ℕ) (hb : b ≤ c) :
    ∀ e g h, e < a → g < d+b → h < a+b → ht D (cm Q p) e g h = 0 := by
  induction b with
  | zero => exact base
  | succ b ih =>
    intro e g h he hg hh
    let n := g-(d-1)
    let l := h-(a-1)
    have gn : g-n < d := by unfold n; omega
    have hl : h-l < a := by unfold l; omega
    rw [show g=g-n+n by unfold n; omega,show h=h-l+l by unfold l; omega]
    apply enlarge_test _ he hl gn
    intro y hy
    simp only [mem_insert,mem_singleton] at hy
    refine Eq.trans ?_ (ht_mult _ (tight_mem hq hc hp) (ih (by omega)) hb
      (n:=n) (l:=y) (by unfold n; omega) (by unfold l at *; omega))
    apply congrArg
    funext r k t
    rw [mul_comm 2 n,mul_comm 2 y,pow_mul,pow_mul]
    ring

#print axioms grow
end
end Harborth.Even47.Ordered
