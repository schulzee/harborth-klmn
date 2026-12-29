import TwoEven47DescentOrth
namespace Harborth.TwoEven47.Inject
open Harborth.Even47 MvPolynomial Finset
noncomputable section
variable {a b : ℕ}
set_option maxHeartbeats 900000
variable {G : B1 a b} {T : Tail a b} {J : Poly a b}

theorem Next.ready (H : Next G T J) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (d : J = T.r 0 + rev (T.r 0)) : Ready G T J := by
  refine ⟨⟨H.toStrong.reg,span_mono (by intros;omega) H.cen,H.sym,H.vanJ⟩,H.alt ha hb,?_⟩
  have hn : T.r 0 ∈ span a b (slim a b) :=
    span_mono (by rintro _ _ _ _ ⟨n,k⟩;unfold slim;omega) (H.toStrong.r_mem 0)
  have cap : xi * X 1 * J * T.r 0 ∈ four a b (4*a-2) (4*b-2) (2*(a+b)-2) (2*(a+b)-2) := by
    have k : xi * X 1 * J ∈ span a b (fun x y s t => x+s+2 ≤ 2*a ∧ y+t+2 ≤ 2*b ∧
        x+t+1 ≤ a+b ∧ y+s+1 ≤ a+b) := by
      rw [show (xi * X 1 : Poly a b) = mono 1 1 0 0 + mono 0 1 1 0 by simp [xi,mono]; ring,
        add_mul]
      exact Submodule.add_mem _ (shift_mem H.bounds (by unfold slim; intros;omega))
        (shift_mem H.bounds (by unfold slim; intros;omega))
    exact span_mul k hn (by unfold slim;intros;omega)
  intro e he g hg h hh y hy
  rw [half_calc ha hb (H.alt ha hb) H.vanJ
    (span_mono (by unfold slim;intros;omega) H.bounds) d
    (span_mono (by unfold slim;intros;omega) hn) cap (H.orth d) e he.le g hg h hh y hy]
  have z : mono e y g h + mono g y e h ∈ span a b (fun _ _ s t => s<a ∧ t≤b) :=
    Submodule.add_mem _ (mono_mem ⟨hg,hh⟩) (mono_mem ⟨he,hh⟩)
  have k := free_target G (span_mul z H.rest (by intros;omega))
  rw [mul_add,map_add,CharTwo.add_eq_zero] at k
  exact k

theorem Next.prepared (H : Next G T J) (ha : 2 ≤ a) (hb : 2 ≤ b) :
    Prepared G J := by
  obtain ⟨S,k,d⟩ := H.adjusted ha hb
  refine ⟨S,S,k.ready ha hb d,k.swap.ready hb ha ?_,fun _ _ => rfl⟩
  rw [d,map_add,swap_rev]
  rfl

#print axioms Next.prepared
