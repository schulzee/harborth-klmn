import Even47StripTestExpand
namespace Harborth.Even47.Ordered
open Limits
noncomputable section
variable {a d c t : ℕ} {D : B1 a d}
set_option maxHeartbeats 900000

theorem col_col (ha : 0 < a) (f : col D c) (g : col D t) :
    viaSum D (fun i p q r => (s p + s r) * (u i + u q) *
      (u i ^ (d-1+c) * colVal ha f (s p) (s r) (u q)) *
      (u i ^ (d-1+t) * colVal ha g (s p) (s r) (u q))) = 0 := by
  simp only [← mul_assoc]
  apply expand_col ha g _ (fun i p q r => s p) (fun i p q r => s r) (fun i p q r => u q)
  intro m b k
  refine Eq.trans (congrArg (viaSum D) ?_) (col_bound
    (m:=d-1+c+(d-1+t)) (e:=b.val) (g:=m.val) (b:=k.val)
    ha f (by omega) (by omega))
  funext i p q r
  rw [col_grid ha]
  simp only [pow_add]; ring

#print axioms col_col

theorem col_rev_col (ha : 0 < a) (f : col D c) (g : col D t) :
    viaSum D (fun i p q r => (s p + s r) * (u i + u q) *
      (u i ^ (d-1+c) * colVal ha f (s p) (s r) (u q)) *
      (u q ^ (d-1+t) * colVal ha g (s r) (s p) (u i))) = 0 := by
  simp only [← mul_assoc]
  apply expand_col ha g _ (fun i p q r => s r) (fun i p q r => s p) (fun i p q r => u i)
  intro m b k
  refine Eq.trans (congrArg (viaSum D) ?_) (col_bound
    (m:=d-1+c+m.val) (e:=k.val) (g:=d-1+t) (b:=b.val)
    ha f (by omega) (by omega))
  funext i p q r
  rw [col_grid ha]
  simp only [pow_add]; ring

#print axioms col_rev_col

theorem col_rev_row (ha : 0 < a) (f : col D c) (g : row D t) :
    viaSum D (fun i p q r => (s p + s r) * (u i + u q) *
      (u i ^ (d-1+c) * colVal ha f (s p) (s r) (u q)) *
      (s r ^ (a-1+t) * rowVal ha g (u q) (s p) (u i))) = 0 := by
  simp only [← mul_assoc]
  apply expand_row ha g _ (fun i p q r => u q) (fun i p q r => s p) (fun i p q r => u i)
  intro k b m
  refine Eq.trans (congrArg (viaSum D) ?_) (col_bound
    (m:=d-1+c+m.val) (e:=k.val) (g:=b.val) (b:=a-1+t)
    ha f (by omega) (by omega))
  funext i p q r
  rw [col_grid ha]
  simp only [pow_add]; ring

#print axioms col_rev_row

theorem row_row (ha : 0 < a) (f : row D c) (g : row D t) :
    viaSum D (fun i p q r => (s p + s r) * (u i + u q) *
      (s p ^ (a-1+c) * rowVal ha f (u i) (s r) (u q)) *
      (s p ^ (a-1+t) * rowVal ha g (u i) (s r) (u q))) = 0 := by
  simp only [← mul_assoc]
  apply expand_row ha g _ (fun i p q r => u i) (fun i p q r => s r) (fun i p q r => u q)
  intro k b m
  refine Eq.trans (congrArg (viaSum D) ?_) (row_bound
    (m:=b.val) (e:=a-1+c+(a-1+t)) (g:=m.val) (b:=k.val)
    ha f (by omega) (by omega))
  funext i p q r
  rw [row_grid ha]
  simp only [pow_add]; ring

#print axioms row_row

theorem row_rev_col (ha : 0 < a) (f : row D c) (g : col D t) :
    viaSum D (fun i p q r => (s p + s r) * (u i + u q) *
      (s p ^ (a-1+c) * rowVal ha f (u i) (s r) (u q)) *
      (u q ^ (d-1+t) * colVal ha g (s r) (s p) (u i))) = 0 := by
  simp only [← mul_assoc]
  apply expand_col ha g _ (fun i p q r => s r) (fun i p q r => s p) (fun i p q r => u i)
  intro m b k
  refine Eq.trans (congrArg (viaSum D) ?_) (row_bound
    (m:=m.val) (e:=a-1+c+k.val) (g:=d-1+t) (b:=b.val)
    ha f (by omega) (by omega))
  funext i p q r
  rw [row_grid ha]
  simp only [pow_add]; ring

#print axioms row_rev_col

theorem row_rev_row (ha : 0 < a) (f : row D c) (g : row D t) :
    viaSum D (fun i p q r => (s p + s r) * (u i + u q) *
      (s p ^ (a-1+c) * rowVal ha f (u i) (s r) (u q)) *
      (s r ^ (a-1+t) * rowVal ha g (u q) (s p) (u i))) = 0 := by
  simp only [← mul_assoc]
  apply expand_row ha g _ (fun i p q r => u q) (fun i p q r => s p) (fun i p q r => u i)
  intro k b m
  refine Eq.trans (congrArg (viaSum D) ?_) (row_bound
    (m:=m.val) (e:=a-1+c+k.val) (g:=b.val) (b:=a-1+t)
    ha f (by omega) (by omega))
  funext i p q r
  rw [row_grid ha]
  simp only [pow_add]; ring

#print axioms row_rev_row

end
end Harborth.Even47.Ordered
