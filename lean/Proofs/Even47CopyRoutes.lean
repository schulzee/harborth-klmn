import Even47CopyCount

/-! Global part of L5.2. A statement about the realization of individual
strands suffices; no aggregate crossing counts occur in this input. -/
namespace Harborth.Even47.Copy
open Finset Harborth.MainConjecture Harborth.TripArc Harborth.TripArc.Cut Harborth.Even47.Parity
noncomputable section
variable {l m n t : ℕ}

def oldStar (p : Port l m) (v : Fin n) : Upper.Edge l m n :=
  Sum.elim (fun i => .inr (.inr (v,i))) (fun j => .inr (.inl (j,v))) p

def newStar (p : Port l m) (v : Fin n) : Upper.Edge n l m :=
  Sum.elim (fun i => .inl (v,i)) (fun j => .inr (.inr (j,v))) p

def clone (a : Fin t) (v : Fin n) : Fin (t*n) := finProdFinEquiv (a,v)

structure Routes (D : Drawing l m n) (E : Drawing (t*n) l m) (L : Fin n → Layout l m) : Prop where
  fixed : ∀ i j : Fin l × Fin m, score E (bc.edge i) (bc.edge j) = score D (ab.edge i) (ab.edge j)
  single : ∀ (i : Fin l × Fin m) (p : Port l m) (a : Fin t) (v : Fin n),
    score E (bc.edge i) (newStar p (clone a v)) = score D (ab.edge i) (oldStar p v)
  stars : ∀ (p q : Port l m) (a b : Fin t) (v w : Fin n),
    score E (newStar p (clone a v)) (newStar q (clone b w)) =
      score D (oldStar p v) (oldStar q w) + if v = w then (L v).cell p q a b else 0

def Routing : Prop := ∀ l m n t : ℕ, 0 < l → 0 < m → 0 < n → 0 < t →
  ∀ D : Drawing l m n, D.asOrdinary.StraightMeetings →
    ∃ (o : Fin n → Order l m), ∀ (L : Fin n → Layout l m), (∀ v, (L v).o = o v) →
      ∃ E : Drawing (t*n) l m, E.asOrdinary.StraightMeetings ∧ Routes D E L

lemma sum_clone (f : Fin (t*n) → ℕ) :
    ∑ i, f i = ∑ a : Fin t, ∑ v : Fin n, f (clone a v) := by
  rw [← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
  rfl

lemma two_clone (f : Fin (t*n) → Fin (t*n) → ℕ) (g : Fin n → Fin n → ℕ)
    (h : Fin n → Fin t → Fin t → ℕ)
    (e : ∀ a b v w, f (clone a v) (clone b w) = g v w + if v = w then h v a b else 0) :
    ∑ i, ∑ j, f i j = t^2*(∑ v, ∑ w, g v w) + ∑ v, ∑ a, ∑ b, h v a b := by
  rw [sum_clone]
  simp_rw [sum_clone (t:=t) (n:=n) (f:=fun j => f _ j),e,sum_add_distrib]
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,sum_ite_eq,mem_univ,
    if_true,← mul_sum]
  rw [sum_comm (f:=fun a v => ∑ b, h v a b)]
  ring

variable {D : Drawing l m n} {E : Drawing (t*n) l m} {L : Fin n → Layout l m}

theorem stars_count (R : Routes D E L) {k r : ℕ}
    (f : Fin k → Port l m) (g : Fin r → Port l m) (c : ℕ)
    (local_count : ∀ v, (∑ i, ∑ j, ∑ a : Fin t, ∑ b, (L v).cell (f i) (g j) a b) = c) :
    (∑ i, ∑ j, ∑ v : Fin (t*n), ∑ w, score E (newStar (f i) v) (newStar (g j) w)) =
      t^2*(∑ i, ∑ j, ∑ v : Fin n, ∑ w, score D (oldStar (f i) v) (oldStar (g j) w)) + n*c := by
  have aux (i j) := two_clone
    (fun v w => score E (newStar (f i) v) (newStar (g j) w))
    (fun v w => score D (oldStar (f i) v) (oldStar (g j) w))
    (fun v => (L v).cell (f i) (g j) (t:=t)) (R.stars (f i) (g j))
  simp only [aux,sum_add_distrib,← mul_sum]
  congr 1
  let u := fun i j v => ∑ a : Fin t, ∑ b, (L v).cell (f i) (g j) a b
  change (∑ i, ∑ j, ∑ v, u i j v) = _
  have e (i) : (∑ j, ∑ v, u i j v) = ∑ v, ∑ j, u i j v := sum_comm
  simp_rw [e]
  rw [sum_comm]
  simp only [u,local_count,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

theorem single_count (R : Routes D E L) {k : ℕ} (f : Fin k → Port l m) :
    (∑ i : Fin l × Fin m, ∑ j, ∑ v : Fin (t*n), score E (bc.edge i) (newStar (f j) v)) =
      t*(∑ i : Fin l × Fin m, ∑ j, ∑ v : Fin n, score D (ab.edge i) (oldStar (f j) v)) := by
  simp only [sum_clone (t:=t) (n:=n),R.single,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,← mul_sum]


lemma block_array {k r u a b c d : ℕ} (X : Drawing l m n)
    (C : Cut l m n a b) (F : Cut l m n c d)
    (e : Fin k × Fin u ≃ Fin a × Fin b) (f : Fin r × Fin u ≃ Fin c × Fin d) :
    block X C F =
      ∑ i, ∑ j, ∑ v, ∑ w, score X (C.edge (e (i,v))) (F.edge (f (j,w))) := by
  unfold block
  rw [← e.sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  have g (v) : (∑ z, score X (C.edge (e (i,v))) (F.edge z)) =
      ∑ j, ∑ w, score X (C.edge (e (i,v))) (F.edge (f (j,w))) := by
    rw [← f.sum_comp,Fintype.sum_prod_type]
  simp_rw [g]
  exact sum_comm

lemma block_one {k u a b c d : ℕ} (X : Drawing l m n)
    (C : Cut l m n a b) (F : Cut l m n c d)
    (f : Fin k × Fin u ≃ Fin c × Fin d) :
    block X C F = ∑ i, ∑ j, ∑ w, score X (C.edge i) (F.edge (f (j,w))) := by
  unfold block
  refine sum_congr rfl fun i _ => ?_
  rw [← f.sum_comp,Fintype.sum_prod_type]

theorem new_ab (R : Routes D E L) :
    Bip.count (ab.draw E) = t^2*Bip.count (ca.draw D)+n*t.choose 2*z l := by
  have e : block E ab ab = t^2*block D ca ca + n*(2*(t.choose 2*z l)) := by
    rw [block_array E ab ab (Equiv.prodComm _ _) (Equiv.prodComm _ _),
        block_array D ca ca (Equiv.prodComm _ _) (Equiv.prodComm _ _)]
    exact stars_count R Sum.inl Sum.inl _ (fun v =>
      (L v).pure Sum.inl Sum.inl_injective (L v).balanced.pureL t)
  rw [← double,← double] at e
  linarith only [e]

theorem new_ac (R : Routes D E L) :
    Bip.count (ca.draw E) = t^2*Bip.count (bc.draw D)+n*t.choose 2*z m := by
  have e : block E ca ca = t^2*block D bc bc + n*(2*(t.choose 2*z m)) := by
    rw [block_array E ca ca (Equiv.refl _) (Equiv.refl _),
        block_array D bc bc (Equiv.refl _) (Equiv.refl _)]
    exact stars_count R Sum.inr Sum.inr _ (fun v =>
      (L v).pure Sum.inr Sum.inr_injective (L v).balanced.pureR t)
  rw [← double,← double] at e
  linarith only [e]

theorem new_bc (R : Routes D E L) : Bip.count (bc.draw E) = Bip.count (ab.draw D) := by
  have h : block E bc bc = block D ab ab := by
    unfold block
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => R.fixed _ _
  rw [← double,← double] at h
  omega

theorem new_a (R : Routes D E L) :
    block E ab ca = t^2*block D bc ca + n*t.choose 2*(l*m/2) := by
  rw [block_symm D bc ca,
    block_array E ab ca (Equiv.prodComm _ _) (Equiv.refl _),
    block_array D ca bc (Equiv.prodComm _ _) (Equiv.refl _),
    Nat.mul_assoc n]
  exact stars_count R Sum.inl Sum.inr _ (fun v => (L v).mixed t)

theorem new_b (R : Routes D E L) : block E ab bc = t*block D ab ca := by
  rw [block_symm E ab bc,block_one E bc ab (Equiv.prodComm _ _),
      block_one D ab ca (Equiv.prodComm _ _)]
  exact single_count R Sum.inl

theorem new_c (R : Routes D E L) : block E bc ca = t*block D ab bc := by
  rw [block_one E bc ca (Equiv.refl _),block_one D ab bc (Equiv.refl _)]
  exact single_count R Sum.inr

theorem six_copy (R : Routes D E L) : six E = (six D).copy l m n t := by
  simp only [six,Six.copy,Six.step,half,new_ab R,new_ac R,new_bc R,new_a R,new_b R,new_c R]
  push_cast
  rfl

theorem localCopy_of_routing (route : Routing) : LocalCopy Realized := by
  intro l m n w t h ht
  obtain ⟨a,b,c,D,st,rfl⟩ := h
  obtain ⟨o,r⟩ := route l m n t a b c ht D st
  choose L e using fun v => layout_exists (o v)
  obtain ⟨E,s,u⟩ := r L e
  exact ⟨Nat.mul_pos ht c,a,b,E,s,six_copy u⟩

#print axioms six_copy
#print axioms localCopy_of_routing
end
end Harborth.Even47.Copy
