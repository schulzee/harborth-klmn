import Even47Slot

/-! R95 §6. Exchange the two classes of the table and every grid node. -/
namespace Harborth.TwoEven47.Exchange
open Even47 Even47.Ordered Even47.Path Finset MvPolynomial
noncomputable section
variable {a d : ℕ}

def side : T a d ≃ T d a := Equiv.sumComm _ _
def edge : E a d ≃ E d a := Equiv.sumCongr (Equiv.prodComm _ _) side
def point : V a d ≃ V d a := Equiv.optionCongr side

theorem edge_edge (e : E a d) : edge (edge e) = e := by rcases e with e|p|q <;> rfl

theorem incident (e f : E a d) :
    Disjoint (ends (edge e)) (ends (edge f)) ↔ Disjoint (ends e) (ends f) := by
  rcases e with p|i|j <;> rcases f with q|k|l <;>
    simp [edge,side,ends,Finset.disjoint_left,and_comm]

theorem ends_edge (v : V a d) (e : E a d) :
    point v ∈ ends (edge e) ↔ v ∈ ends e := by
  rcases v with _|⟨i|j⟩ <;> rcases e with p|k|l <;> simp [point,edge,side,ends,or_comm]

theorem boundary_edge (x : E a d → F) (h : boundary x = 0) :
    boundary (fun e : E d a => x (edge e)) = 0 := by
  funext v
  obtain ⟨i,rfl⟩ := point.surjective v
  rw [boundary,← (edge : E a d ≃ E d a).sum_comp]
  simp only [ends_edge,edge_edge]
  exact congrFun h i

def graph (D : B1 a d) : B1 d a where
  R e f := D.R (edge e) (edge f)
  diag e := D.diag _
  incident e f h g := D.incident _ _ (edge.injective.ne h) (mt (incident e f).mp g)
  separate e f h := D.separate _ _ ((incident e f).mpr h)
  cycles x y hx hy := by
    have h := D.cycles _ _ (boundary_edge x hx) (boundary_edge y hy)
    rw [← (edge : E d a ≃ E a d).sum_comp] at h
    refine Eq.trans ?_ h
    apply sum_congr rfl
    intro e _
    rw [← (edge : E d a ≃ E a d).sum_comp
      (fun f => x (edge (edge e)) * y (edge f) * D.R (edge e) f)]
    simp only [edge_edge]

def scalar : K a d ≃+* K d a :=
  IsFractionRing.ringEquivOfRingEquiv
    (renameEquiv F (Equiv.sumCongr (side : T a d ≃ T d a) (side : T a d ≃ T d a))).toRingEquiv

theorem sx (p : A a) : scalar (s (d:=d) p) = u p := by
  rw [s,node,scalar,IsFractionRing.ringEquivOfRingEquiv_algebraMap,
    AlgEquiv.coe_ringEquiv,renameEquiv_apply,rename_X]
  rfl
theorem uy (q : A d) : scalar (u (a:=a) q) = s q := by
  rw [u,node,scalar,IsFractionRing.ringEquivOfRingEquiv_algebraMap,
    AlgEquiv.coe_ringEquiv,renameEquiv_apply,rename_X]
  rfl

#print axioms graph
#print axioms sx
end
end Harborth.TwoEven47.Exchange
