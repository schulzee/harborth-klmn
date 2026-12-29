import Even47Expand
import Even47Evaluation
namespace Harborth.Even47.Ordered
open Polynomial Finset Harborth.Even47.Cube Limits
noncomputable section
variable {a d c : ℕ} {D : B1 a d}

theorem col_dvd (ha : 0 < a) (f : col D c) (m : Fin (d-(c+4))) :
    (X + C (X : (K a d)[X])) ∣ bi (j:=c+4) (fun h b => f.val ((h,m),b)) := by
  obtain ⟨v,hv,e⟩ := f.property.1
  rw [← e]
  exact row_factor ha hv m

def dc (ha : 0 < a) (f : col D c) (m : Fin (d-(c+4))) (b h : ℕ) :=
  (((col_dvd ha f m).choose).coeff b).coeff h

def colVal (ha : 0 < a) (f : col D c) (x y v : K a d) :=
  ∑ m : Fin (d-(c+4)), ∑ b : Fin (a-4), ∑ h : Fin (a-(c+4)),
    dc ha f m b.val h.val * y ^ h.val * x ^ b.val * v ^ m.val

theorem col_grid (ha : 0 < a) (f : col D c) (x : K a d) (r : A a) (q : A d) :
    gridValue f.val x r q = (x+s r)*colVal ha f x (s r) (u q) := by
  unfold gridValue colVal
  rw [Fintype.sum_prod_type,sum_comm,mul_sum]
  apply sum_congr rfl
  intro m _
  have e := Limits.expand (col_dvd ha f m).choose_spec
    (fun h t ht => trim_degree f.property (h,m) t ht) x (s r)
  simp only [dc,← sum_mul]
  simp only [← sum_mul] at e
  rw [← mul_assoc,← e]
  simp only [sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
#print axioms col_grid

theorem row_dvd (ha : 0 < a) (f : row D c) (h : Fin (a-(c+4))) :
    (X + C (X : (K a d)[X])) ∣ bi (j:=c+4) (fun m b => f.val ((h,m),b)) := by
  obtain ⟨v,⟨hv,hk⟩,e⟩ := f.property.1
  rw [← e]
  exact col_factor ha hv hk h

def br (ha : 0 < a) (f : row D c) (h : Fin (a-(c+4))) (b m : ℕ) :=
  (((row_dvd ha f h).choose).coeff b).coeff m

def rowVal (ha : 0 < a) (f : row D c) (x y v : K a d) :=
  ∑ h : Fin (a-(c+4)), ∑ b : Fin (d-4), ∑ m : Fin (d-(c+4)),
    br ha f h b.val m.val * v ^ m.val * x ^ b.val * y ^ h.val

theorem row_grid (ha : 0 < a) (f : row D c) (x : K a d) (r : A a) (q : A d) :
    gridValue f.val x r q = (x+u q)*rowVal ha f x (s r) (u q) := by
  unfold gridValue rowVal
  rw [Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro h _
  have e := Limits.expand (row_dvd ha f h).choose_spec
    (fun m t ht => trim_degree f.property (h,m) t ht) x (u q)
  simp only [br,← sum_mul]
  simp only [← sum_mul] at e
  rw [← mul_assoc,← e]
  simp only [sum_mul]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
#print axioms row_grid
end
end Harborth.Even47.Ordered
