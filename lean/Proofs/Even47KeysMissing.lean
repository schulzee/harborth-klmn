import Even47KeysFold
namespace Harborth.Even47.Ordered
open Finset Harborth.Even47.Path Support
noncomputable section
variable {a d i m c p q e g h : ℕ} {D : B1 a d} {J Q : Slot a d}
set_option maxHeartbeats 1300000

variable {U : ℕ → Slot a d}

def colFlip (a d : ℕ) : Slot a d →ₗ[K a d] Slot a d where
  toFun V := fun k r b t => V b r k t
  map_add' := by intros;rfl
  map_smul' := by intros;rfl

theorem colFlip_mono (z : Powers) :
    colFlip a d (mono z) = mono ⟨z.v,z.s,z.u,z.y⟩ := by
  funext k r b t
  simp only [colFlip,LinearMap.coe_mk,AddHom.coe_mk,mono];ring

theorem missing (tw : Tower J U) (tests : HorizontalTests D (wSlot a d * J)) (m : ℕ)
    (S : Finset Powers) (f : Powers → K a d) (hs : ∀ z ∈ S, colCap d z ∧ z.s+z.y+3 ≤ 2*a)
    (alt : AltRows Q) (rep : Q = ∑ z ∈ S, f z • mono z) :
    (∑ z ∈ S with z.v < z.u, f z * testPair D (U m) z.u z.v
      (balanced a z).s (balanced a z).y) =
    ∑ z ∈ S, f z * hmon D (U m) z.u (balanced a z).s z.v (balanced a z).y := by
  let F := fun z : Powers => f z * hmon D (U m) z.u (balanced a z).s z.v (balanced a z).y
  let upper := ∑ z ∈ S with ¬ z.v < z.u, f z • mono (a:=a) (d:=d) z
  have decomp : lower a d S f + upper = Q :=
    (sum_filter_add_sum_filter_not S _ (fun z => f z • mono z)).trans rep.symm
  have swap : foldRow a d (colFlip a d (lower a d S f)) = foldRow a d upper := by
    have tri (k r b) : lower a d S f b r k r = upper k r b r := by
      apply add_left_cancel (a:=lower a d S f k r b r)
      rw [lower_half S f (fun z hz => (hs z hz).1) alt rep,← decomp]
      rfl
    funext k r b t
    simp only [foldRow,colFlip,LinearMap.coe_mk,AddHom.coe_mk,tri]
  have q := congrArg (pairH D (U m)) swap
  simp only [lower,upper,map_sum,map_smul,smul_eq_mul,colFlip_mono] at q
  change _ = ∑ z ∈ S, F z
  rw [← sum_filter_add_sum_filter_not S (fun z => z.v < z.u) F]
  simp only [testPair,mul_add,sum_add_distrib]
  apply congrArg (fun x => (∑ z ∈ S with z.v < z.u, F z) + x)
  refine Eq.trans ?_ (q.trans ?_)
  · apply sum_congr rfl;intro z hz
    obtain ⟨hz,hlt⟩ := mem_filter.mp hz
    obtain ⟨hc,hr⟩ := hs z hz
    have hc' : colCap d ⟨z.v,z.s,z.u,z.y⟩ := by simp only [colCap] at *;omega
    exact congrArg (f z * ·) (fold_balanced tw tests m ⟨z.v,z.s,z.u,z.y⟩
      (by unfold colCap at hc;dsimp;omega) hc' hr).symm
  · apply sum_congr rfl;intro z hz
    obtain ⟨hz,hlt⟩ := mem_filter.mp hz
    obtain ⟨hc,hr⟩ := hs z hz
    exact congrArg (f z * ·) (fold_balanced tw tests m z (by unfold colCap at hc;omega) hc hr)

#print axioms missing
end
end Harborth.Even47.Ordered
