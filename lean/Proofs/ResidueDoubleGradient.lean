import ResidueDoubleFlip
namespace Harborth.ResidueDouble
noncomputable section
variable {K : Type} [Field K] [Infinite K] [CharP K 2] {a b c n : ℕ}
  {F : Tensor K} {D : Labels K a b c}

def U (F : Tensor K) (x y : K) := jet (fun t => F (x,y) (t+x,y))
def tang (F : Tensor K) (x z : K) := jet (fun t => F (line z x) (line z (t+x)))

omit [CharP K 2] in
lemma tangent (h : Caps a b c F) (x z : K) :
    tang F x z = U F x (x+z) + U (flip F) (x+z) x := by
  let G (t u : K) := F (line z x) (t+x,u+(x+z))
  have r := jet_diag (F:=G) (n:=b+c) (m:=a+c)
    (fun y => (h.A _ (y+(x+z))).shift x) (fun t => (h.B _ (t+x)).shift (x+z))
  simpa only [G,zero_add,add_assoc,tang,line,U,flip,Prod.swap_prod_mk] using r

lemma uA (h : Caps a b c F) (e : Adj D F) (i) (x : K) : U F x (D.s i) = 0 := by
  have hz : (fun t => F (x,D.s i) (t+x,D.s i)) = fun _ => 0 :=
    funext fun t => starA h e i _ _
  rw [U,hz,jet_zero]

omit [CharP K 2] in
lemma udeg (h : Caps a b c F) (l : K → K × K)
    (hd : ∀ p, Deg n (fun x => F p (l x)))
    (ht : ∀ p t, Deg n (fun x => F p (t+(l x).1,(l x).2))) :
    Deg (n+n) (fun x => U F (l x).1 (l x).2) := by
  apply Deg.jet_family (n:=b+c) (F:=fun t x => F (l x) (t+(l x).1,(l x).2))
  · exact fun x => (h.A _ _).shift _
  intro t
  apply Deg.diag (F:=fun x y => F (l x) (t+(l y).1,(l y).2))
  · exact fun y => (hd _).eq (fun x => h.symm _ _)
  · exact fun x => ht _ _

lemma uC (h : Caps a b c F) (e : Adj D F) (k) (x : K) :
    U F x (x+D.w k) = 0 := by
  have dg := udeg h (line (D.w k)) (n:=a+b) (fun p => h.C p _) (by
    intro p t
    refine ((h.C p (D.w k + t)).shift t).eq ?_
    intro y
    simp only [line]
    rw [add_right_comm y t (D.w k+t),← add_assoc,twice,add_comm y t])
  refine dg.zero (D.ic k) (by simp; omega) ?_ x
  rintro (j|i)
  · change U F (D.t j) (D.t j+D.w k) = 0
    have hz : (fun t => F (line (D.w k) (D.t j)) (line (D.w k) (t+D.t j))) = fun _ => 0 :=
      funext fun t => starC h e k _ _
    have eq := tangent h (D.t j) (D.w k)
    rw [tang,hz,jet_zero,show U (flip F) (D.t j + D.w k) (D.t j) = 0 from uA h.flip (e.flip h) j _,add_zero] at eq
    exact eq.symm
  · change U F (D.s i + D.w k) (D.s i + D.w k + D.w k) = 0
    rw [twice,uA h e]

lemma u_zero (h : Caps a b c F) (e : Adj D F) (x y : K) : U F x y = 0 := by
  let bad := Set.range (fun ij : Fin (2*a+1) × Fin (2*c) => D.s ij.1 + D.w ij.2)
  have dg := udeg h (row y) (n:=b+c) (fun p => h.A p _) (by
    intro p t
    exact ((h.A p y).shift t).eq (by intro u; simp only [row,add_comm u t]))
  refine dg.extend (g:=fun _ => 0) (m:=0) ⟨0,by simp,fun _ => Polynomial.eval_zero⟩
    bad (Set.finite_range _) ?_ x
  intro r hr
  have hi : Function.Injective (nodes D.s D.w r) := inj D.si D.wi (by
    intro i j eq
    exact hr ⟨(i,j),by simp [eq,add_comm (D.w j) r,twice]⟩)
  have db := udeg h (col r) (n:=a+c) (fun p => h.B p _) (fun p t => h.B p (t+r))
  refine db.zero hi (by simp; omega) ?_ y
  rintro (i|k)
  · exact uA h e i _
  · change U F r (D.w k+r) = 0
    rw [add_comm, uC h e]

theorem double_zero (h : Caps a b c F) (e : Adj D F) (x z : K) : tang F x z = 0 := by
  rw [tangent h,u_zero h e,u_zero h.flip (e.flip h),zero_add]

#print axioms double_zero
end
end Harborth.ResidueDouble
