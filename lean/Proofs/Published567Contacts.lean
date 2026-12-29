import Published567CrossDisk

/-! §2. On either side of a visit to c, take the outermost contacts
with a small Euclidean circle. Re-entry is allowed in the discarded piece. -/
namespace Harborth.Arc.Disks
open Harborth.Upper
noncomputable section

structure Contacts (g : unitInterval → Point) (c : Point) (r : ℝ) (U : Set Point) where
  a : unitInterval
  b : unitInterval
  lo : 0 < a
  lt : a < b
  hi : b < 1
  entry : square c (g a) = r^2
  exit : square c (g b) = r^2
  before : ∀ u, u < a → r^2 < square c (g u)
  after : ∀ u, b < u → r^2 < square c (g u)
  localize : ∀ u ∈ Set.Icc a b, g u ∈ U

lemma square_pos {c x : Point} (ne : x ≠ c) : 0 < square c x := by
  unfold square
  by_cases h : x.1 = c.1
  · have k : x.2 ≠ c.2 := fun k => ne (Prod.ext h k)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr k))
  exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr h)) (sq_nonneg _)

theorem contacts {g : unitInterval → Point} {c : Point} {U : Set Point}
    (cont : Continuous g) (inj : Function.Injective g) (op : IsOpen U)
    (hc : c ∈ U) (hit : c ∈ Set.range g) (l : g 0 ∉ U) (h : g 1 ∉ U) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 < r → r < ρ → Nonempty (Contacts g c r U) := by
  obtain ⟨t,rfl⟩ := hit
  obtain ⟨δ,pos,sub⟩ := Metric.isOpen_iff.mp (op.preimage cont) t hc
  let F := (Metric.ball t δ)ᶜ
  have z : (0 : unitInterval) ∈ F := fun u => l (sub u)
  have o : (1 : unitInterval) ∈ F := fun u => h (sub u)
  let d := fun x => square (g t) (g x)
  have cd : Continuous d := by unfold d square; fun_prop
  obtain ⟨v,hv,mn⟩ := (show IsCompact F from Metric.isOpen_ball.isClosed_compl.isCompact).exists_isMinOn
    ⟨0,z⟩ cd.continuousOn
  have pv : 0 < d v := square_pos (inj.ne (fun e => hv (e.symm ▸ Metric.mem_ball_self pos)))
  refine ⟨Real.sqrt (d v), Real.sqrt_pos.mpr pv, ?_⟩
  intro r pr hr
  have far (x) (hx : x ∈ F) : r^2 < d x :=
    ((Real.lt_sqrt pr.le).mp hr).trans_le (mn hx)
  let S := {x | d x ≤ r^2}
  have k : IsCompact S := (isClosed_le cd continuous_const).isCompact
  have dt : d t < r^2 := by simpa [d,square] using pow_pos pr 2
  obtain ⟨a,ha,least⟩ := k.exists_isLeast ⟨t,dt.le⟩
  obtain ⟨b,hb,greatest⟩ := k.exists_isGreatest ⟨t,dt.le⟩
  have left (x) (hx : x < a) : r^2 < d x := lt_of_not_ge (fun e => hx.not_ge (least e))
  have right (x) (hx : b < x) : r^2 < d x := lt_of_not_ge (fun e => hx.not_ge (greatest e))
  have da : d a = r^2 := by
    obtain ⟨x,hx,e⟩ := intermediate_value_Icc' (show (0 : unitInterval) ≤ a from unitInterval.nonneg a) cd.continuousOn
      (show r^2 ∈ Set.Icc (d a) (d 0) from ⟨ha,(far 0 z).le⟩)
    exact (le_antisymm (least e.le) hx.2) ▸ e
  have db : d b = r^2 := by
    obtain ⟨x,hx,e⟩ := intermediate_value_Icc (show b ≤ (1 : unitInterval) from unitInterval.le_one b) cd.continuousOn
      (show r^2 ∈ Set.Icc (d b) (d 1) from ⟨hb,(far 1 o).le⟩)
    exact (le_antisymm hx.1 (greatest e.le)) ▸ e
  have at' : a < t := lt_of_le_of_ne (least dt.le) (fun e => dt.ne (e ▸ da))
  have tb : t < b := lt_of_le_of_ne (greatest dt.le) (fun e => dt.ne (e.symm ▸ db))
  refine ⟨⟨a,b,lt_of_le_of_ne (unitInterval.nonneg _) (fun e => (far 0 z).ne' (e.symm ▸ da)),
    at'.trans tb,lt_of_le_of_ne (unitInterval.le_one _) (fun e => (far 1 o).ne' (e ▸ db)),
    da,db,left,right,?_⟩⟩
  intro u hu
  have near (x) (hx : x ∈ S) : x ∈ Metric.ball t δ :=
    by_contra fun e => (far x e).not_ge hx
  have aa := near a ha
  have bb := near b hb
  apply sub
  rw [Metric.mem_ball,Subtype.dist_eq,Real.dist_eq,abs_lt] at aa bb ⊢
  have au : a.val ≤ u.val := hu.1
  have ub : u.val ≤ b.val := hu.2
  constructor <;> linarith

#print axioms contacts
end
end Harborth.Arc.Disks

namespace Harborth.TripArc.Ordinary
open Harborth.Upper Harborth.Arc.Disks
noncomputable section
variable {l m n : ℕ} {D : Ordinary l m n} {e d : Edge l m n} {c : Point} {U : Set Point}

structure Isolated (D : Ordinary l m n) (e d : Edge l m n) (c : Point) (U : Set Point) : Prop where
  distinct : e ≠ d
  op : IsOpen U
  center : c ∈ U
  clear : ∀ v, D.pos v ∉ U
  alone : ∀ i, i ≠ e → i ≠ d → Disjoint (Set.range (D.arc i)) U
  only : ∀ x ∈ U, x ∈ Set.range (D.arc e) ∩ Set.range (D.arc d) ↔ x = c

theorem Isolated.last_contacts (C : Isolated D e d c U) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ r : ℝ, 0 < r → r < ρ →
    {x | square c x ≤ r^2} ⊆ U ∧
    Nonempty (Contacts (D.arc e) c r U) ∧ Nonempty (Contacts (D.arc d) c r U) ∧
    Disjoint (Set.range (D.arc e) ∩ (U \ disk c r)) (Set.range (D.arc d)) := by
  obtain ⟨δ,pδ,sub⟩ := Metric.isOpen_iff.mp C.op c C.center
  have both := (C.only c C.center).mpr rfl
  have arm (i) (hit : c ∈ Set.range (D.arc i)) :=
    contacts (D.cont i) (D.simple i) C.op C.center hit
      (by rw [D.start]; exact C.clear _) (by rw [D.finish]; exact C.clear _)
  obtain ⟨a,pa,first⟩ := arm e both.1
  obtain ⟨b,pb,second⟩ := arm d both.2
  refine ⟨min δ (min a b),lt_min pδ (lt_min pa pb),?_⟩
  intro r pr hr
  obtain ⟨rd,ra,rb⟩ := (lt_min_iff.mp hr).imp_right lt_min_iff.mp
  refine ⟨?_,first r pr ra,second r pr rb,Set.disjoint_left.mpr ?_⟩
  · intro x hx
    change (x.1-c.1)^2 + (x.2-c.2)^2 ≤ r^2 at hx
    apply sub
    rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
    constructor <;> apply lt_of_le_of_lt _ rd
    · nlinarith [sq_abs (x.1-c.1),sq_nonneg (x.2-c.2)]
    · nlinarith [sq_abs (x.2-c.2),sq_nonneg (x.1-c.1)]
  · rintro x ⟨mem,hx,off⟩ hit
    have eq := (C.only x hx).mp ⟨mem,hit⟩
    apply off
    rw [eq]
    simpa [disk,square] using pow_pos pr 2

#print axioms Isolated.last_contacts
end
end Harborth.TripArc.Ordinary
