"""Finite checks for the paper, version 4 (python3.12, standard library, one core).
They test numbers and identities of the text. No proof uses them.
Usage: python3.12 -B checks.py [quick]
Statements are named by their titles in the paper or by the labels of the TeX source (eq:..., lem:...), not by numbers.
"""
import random, sys
from itertools import combinations, product

# ---------- GF(2^16), polynomial 0x1100b ----------
EXP=[0]*131072; LOG=[0]*65536
v=1
for i in range(65535):
    EXP[i]=v; LOG[v]=i
    v<<=1
    if v&0x10000: v^=0x1100b
assert v==1 and len(set(EXP[:65535]))==65535
for i in range(65535,131072): EXP[i]=EXP[i-65535]
def mul(a,b): return EXP[LOG[a]+LOG[b]] if a and b else 0
def inv(a): return EXP[65535-LOG[a]]
def pw(a,e): return 1 if e==0 else (0 if a==0 else EXP[(LOG[a]*e)%65535])

def rank_null(rows,ncols,want=False):
    """rank of a matrix over GF(2^16); with want=True also a basis of the null space."""
    rows=[r[:] for r in rows]; piv=[]; r=0
    for c in range(ncols):
        k=next((i for i in range(r,len(rows)) if rows[i][c]),None)
        if k is None: continue
        rows[r],rows[k]=rows[k],rows[r]
        t=LOG[inv(rows[r][c])]
        rows[r]=[EXP[LOG[x]+t] if x else 0 for x in rows[r]]
        pr=rows[r]
        for i in range(len(rows)):
            if i!=r and rows[i][c]:
                l=LOG[rows[i][c]]; ri=rows[i]
                rows[i]=[(ri[j]^EXP[LOG[pr[j]]+l]) if pr[j] else ri[j] for j in range(ncols)]
        piv.append(c); r+=1
        if r==len(rows): break
    if not want: return r
    free=[c for c in range(ncols) if c not in piv]; basis=[]
    for f in free:
        w=[0]*ncols; w[f]=1
        for i,c in enumerate(piv): w[c]=rows[i][f]
        basis.append(w)
    return r,basis

def weights(xs):
    out=[]
    for i,x in enumerate(xs):
        w=1
        for j,y in enumerate(xs):
            if j!=i: w=mul(w,x^y)
        out.append(inv(w))
    return out

z=lambda h:(h//2)*((h-1)//2) if h>0 else 0
def H(l,m,n): return z(l)*z(m)+z(l)*z(n)+z(m)*z(n)+z(l)*(m*n//2)+z(m)*(l*n//2)+z(n)*(l*m//2)

# ---------- 1. arithmetic: Proposition (Upper bound), Lemmas (The target), (Count), (The cost of the diagonal steps), Corollary (K_{1,1,m,n}) ----------
def arithmetic(N=24):
    cnt=0
    for l,m,n in product(range(1,N+1),repeat=3):
        # Proposition (Upper bound), Step 5: clusters on the octahedron
        cl=lambda h:((h+1)//2,h//2); c2=lambda h:h*(h-1)//2
        L,M,K=cl(l),cl(m),cl(n)
        tot=sum(c2(u)*c2(w) for P,Q in ((L,M),(L,K),(M,K)) for u in P for w in Q)
        # sides: A_i {B1,C2},{B2,C1}; B_i {A1,C2},{A2,C1}; C_i {A1,B2},{A2,B1}
        s=lambda P,Q:P[0]*Q[1]+P[1]*Q[0]
        tot+=sum(map(c2,L))*s(M,K)+sum(map(c2,M))*s(L,K)+sum(map(c2,K))*s(L,M)
        assert tot==H(l,m,n)
        if (l-m)%2==0 and l+m>=4:
            a,ah,b,bh=l//2,(l+1)//2,m//2,(m+1)//2; ep=ah-a; k=a+bh
            assert k==ah+b and 2*k==l+m and z(l)==a*(ah-1) and z(m)==b*(bh-1) and z(2*k)==k*(k-1)
            Th=z(l)*(m*n//2)+z(m)*(l*n//2)
            assert H(l,m,n)==z(l)*z(m)+k*(k-1)*z(n)+Th                       # Lemma target
            oA,oB=(n+1)//2,n//2
            # Lemma (Count), the constant: dim F_A + dim F_B >= Theta + [n odd] eps b^2
            L=b*z(l)+a*z(m)
            assert L==a*b*(ah+bh-2) and b*(ah*k-l)==L+ep*b*b and a*(bh*k-m)==L+ep*a*a
            assert Th==n*L+ep*(a*a+b*b)*oB
            assert b*oA*(ah*k-l)+a*oB*(bh*k-m)==Th+(n%2)*ep*b*b
            # Lemma (Level zero): dim F - dim Phi
            assert b*(ah*k-a-ah)-a*(bh*k-b-bh)==ep*(b*b-a*a)
        cnt+=1
    # Corollary (K_{1,1,m,n}): the identities (H12) and the three computations
    Z=lambda p,q:z(p)*z(q)
    for m,n in product(range(1,N+1),repeat=2):
        assert H(1,m,n)==Z(m+1,n+1)-(m//2)*(n//2) and H(2,m,n)==Z(m+2,n+2)-m*n
        h=Z(m+2,n+2)-m*n+(m//2)*(n//2); assert h==H(2,m,n)+(m//2)*(n//2)
        if m%2==0 and n%2==0: assert 4*(Z(m+1,n+3)+Z(m+3,n+1)-m*n)-(m*m+n*n)==8*h
        if m%2==1 and n%2==1: assert 4*(H(1,m+1,n+1)+H(2,m,n)+1)-(m+1)*(n+1)==8*h
        if m%2==0 and n%2==1: assert 4*(Z(m+1,n+2)+Z(m+3,n+2)+2*H(2,m,n)-m*(n+1))-(n+1)**2==16*h
    # Lemma (The cost of the diagonal steps): the sums for one entry o of the list
    for n in range(1,30):
        d=n//2
        for nn in range(n+1):
            o2=2*nn-n                                   # o = o2/2
            pos=lambda h2:max(h2,0)
            if n%2:
                s=sum(pos(abs(o2)-h2) for h2 in range(1,2*d,2))      # twice the sum over omega
                assert 4*s==o2*o2-1
            else:
                o=o2//2
                m2=abs(o)+2*sum(pos(abs(o)-h) for h in range(1,d))
                assert m2==o*o                                        # sum for omega<n' plus g°(n') (with g(n')=g°(n')), times 2
                s=sum(pos(o-h) for h in range(0,d))+sum(pos(-o-h) for h in range(1,d))
                assert 2*s==o*(o+1)
    print("arithmetic: %d triples, all sums of the count and of the lists agree"%cnt)

# ---------- 1b. the ranges of the common part (count, lifts, systems, first space, division), for both parities of the grid ----------
def ranges(N=9):
    """Every bound is a maximum of exponents, so it is enough to compare the maxima. (x,y,s,t) are maxima."""
    cnt=0
    for a,b,ep in product(range(1,N+1),range(1,N+1),(0,1)):
        ah,bh=a+ep,b+ep; k=a+bh; A,B=a+ah,b+bh
        def ok(c):
            nonlocal cnt
            assert c,(a,b,ep); cnt+=1
        def free(*ps):                      # target of xi*eta*product
            ok(1+sum(q[2] for q in ps)<=A-2 and 1+sum(q[3] for q in ps)<=B-2)
        fsum=lambda q:(q[0]+q[2],q[1]+q[3],q[0]+q[3],q[1]+q[2])
        ok(k==ah+b and A+B==2*k and b<=k-1 and a<=k-1)
        for l in range(0,min(a,b)+1):
            ok((ah-l-1)+(b-l-1)<=k-2 and (a-l-1)+(bh-l-1)<=k-2)                     # diagonals
            ok((b-l-1)+(bh+l-1)==B-2 and (ah-l-1)+(a+l-1)==A-2)                     # evaluation, lift
            ok((ah-l-1)+(a+l)==A-1 and k+bh-1>=B)                                    # division of A(s), special nodes
            ok((bh-ah)+(k-1)+1==B and A-1-a==ah-1)                                   # Lemma (Primary moments)
        testA=lambda i,q:q[3]<=b-1 and q[0]<=a+i-1 and ((q[2]<=ah-2 and q[1]<=bh+i-1) or (i>=1 and q[2]<=ah-1 and q[1]<=bh+i-2))
        testB=lambda i,q:q[2]<=a-1 and q[1]<=b+i-1 and ((q[3]<=bh-2 and q[0]<=ah+i-1) or (i>=1 and q[3]<=bh-1 and q[0]<=ah+i-2))
        liftA=lambda l,i,q:q[0]<=a+l-1 and q[3]<=b-1 and ((q[2]<=ah-1 and q[1]<=bh+l-2) or (i==l and q[2]<=ah-2 and q[1]<=bh+l-1))
        liftB=lambda l,i,q:q[1]<=b+l-1 and q[2]<=a-1 and ((q[3]<=bh-1 and q[0]<=ah+l-2) or (i==l and q[3]<=bh-2 and q[0]<=ah+l-1))
        Ag=lambda i,d:[(ah-2-i-d,b-1-i-d,a-1+d,bh-1+d)]+([(ah-1-i-d,b-1-i-d,a-1+d,bh-2+d)] if i+d>=1 else [])
        Bg=lambda i,d:[(a-1-i-d,bh-2-i-d,ah-1+d,b-1+d)]+([(a-1-i-d,bh-1-i-d,ah-2+d,b-1+d)] if i+d>=1 else [])
        star=lambda q:(q[2],q[3],q[0],q[1])
        M=max(a,b)+2
        for i in range(0,M):
            # the ranges of a system are inside the ranges of each lift of level >= max(i,1)
            for l in range(max(i,1),M):
                for q in ((a+i-1,bh+i-1,ah-2,b-1),)+(((a+i-1,bh+i-2,ah-1,b-1),) if i else ()): ok(liftA(l,i,q))
                for q in ((ah+i-1,b+i-1,a-1,bh-2),)+(((ah+i-2,b+i-1,a-1,bh-1),) if i else ()): ok(liftB(l,i,q))
            for d in range(0,M):
                for q in Ag(i,d):
                    if min(q)>=0: ok(all(u<=v for u,v in zip(fsum(q),(A-2-i,B-2-i,k+ep-3-i,k-ep-2-i))))
                for q in Bg(i,d):
                    if min(q)>=0: ok(all(u<=v for u,v in zip(fsum(q),(A-2-i,B-2-i,k-ep-2-i,k+ep-3-i))))
            # like products
            for d in range(0,M):
                for g,h in product(range(i+1),range(i+1)):          # Lemma (Like products), 0<=g,h<=i
                    for G,T in ((Ag,testA),(Bg,testB)):
                        for E in map(star,G(0,d)):
                            if min(E)<0: continue
                            for d1 in range(d):
                                for q in G(i,d1):
                                    if min(q)>=0: free(q,E)
                            ok(T(i+d,(g+E[0],h+E[1],d+E[2],d+E[3])))
        # the constituents of W: P, Q, corrections, small degree; pairs of Proposition 8.7
        I=(ah-2,b-1,a-1,bh-2); P=(ah-2,b-1,a-1,bh-1); Q=(a-1,bh-2,ah-1,b-1)
        for l in range(1,min(a,b)+1):
            ZA=(ah-1,b-1-l,a-1,bh-2); ZB=(a-1-l,bh-1,ah-2,b-1)
            if min(ZA)>=0:
                free(ZA,(a-1,bh-1,ah-2,b-1)); ok(testB(0,ZA) or liftB(1,0,ZA))
                ok(1+ZA[3]+Q[3]<=B-2 and 1+ZA[2]+Q[2]==A-1 and ZA[1]<b and ZA[3]<bh-1)
            if min(ZB)>=0:
                ok(liftA(1,0,ZB) and 1+P[2]+ZB[2]<=A-2 and ZB[0]<a and ZB[1]<bh and ZB[2]<ah-1)
            if min(ZA)>=0 and min(ZB)>=0: free(ZA,ZB)
        if min(I)>=0: ok(testB(0,I)); free(I,(a-1,bh-1,ah-2,b-1))
        if min(P)>=0: ok(liftB(1,0,P))
        if min(Q)>=0: ok(liftA(1,0,Q))
        ok((ah-1)*b*a*(bh-1)==z(A)*z(B))
        # two opposite lifts
        for l,l1 in product(range(1,min(a,b)+1),repeat=2):
            for i in range(0,l+1):
                for g,h in product(range(i+1),range(min(i,l-1)+1)):     # Lemma (Two opposite lifts), 0<=g<=i
                    ok(g+a-1-l1<=a+l-1 and h+bh<=bh+l-1)
                    ok(g+ah-l+(l-i)<=ah and ah<=ah+l1-1 and h+b-1-l<=b-1)
        # Proposition (Division) and Lemma (Start for the next rounds)
        ok((ah-1)+(a-1)==A-2 and (bh-1)+(b-1)==B-2)                                 # Step 1, free target
        ok((ah-2)+a==A-2 and (bh-2)+b==B-2 and 1+2*(ah-2)<=A-2 and 1+2*(bh-2)<=B-2) # restart, free targets
        ok((ah-2)+(ah-1)<=A-2 and 1+(ah-2)+(a-1)==A-2 and 1+(bh-2)+(b-1)==B-2)
        for i in range(0,M):
            ok((A-2-i)-(a-1)==ah-1-i and (B-2-i)-(b-1)==bh-1-i)                     # Step 3
            for d in range(0,M):
                q=(ah-2-i-d,bh-2-i-d,a-1+d,b-1+d)                                   # grades of a reduced system
                if min(q)>=0: ok(all(u<=v for u,v in zip(fsum(q),(A-3-i,B-3-i,k-3-i,k-3-i))))
                for d1 in range(d): ok(1+d1+(a-1)+(ah-2-d)<=A-3 and 1+d1+(b-1)+(bh-2-d)<=B-3)
            # (D1) for an even system and for a system of lift type on an odd grid
            if ep==0: ok(a-1-i<=ah-1-i and a-1<=ah-1)
            else: ok(max(min(a-i,a-1),a-1-i)<=ah-1-i and max(b-1-i,min(b-i,b-1))<=bh-1-i and a<=ah-1 and b<=bh-1)
            if i>=1:                                                                # (D3) is in the boxes and in their exchanged forms
                ok(a+i-2<=(a+i-2 if ep==0 else a+i-1) and b+i-2<=b+i-1 and (a+i-2)+(a-1)<=2*a-3+i)
                ok((b+i-2)+(b-1)<=2*b-3+i and a+i-1<=a+i-1 and a-1<=a)
    print("ranges of the common part: %d comparisons for half-sizes up to %d, both parities"%(cnt,N))

# ---------- tables ----------
def edges_grid(A,B,extra):
    A=list(range(A)); B=list(range(len(A),len(A)+B)); C=list(range(len(A)+len(B),len(A)+len(B)+extra))
    return A,B,C,[(p,q) for p in A for q in B]+[(r,c) for r in A+B for c in C]
def base_table(E):
    n=len(E); R=[[0]*n for _ in E]
    for i,e in enumerate(E):
        for j,f in enumerate(E):
            R[i][j]=sum(1 for p in e for q in f if p<q)%2
        # diagonal is one: p<q occurs once for e=f
    return R
def switch(R,E,i,w):
    """edge i passes over vertex w: add S(e,df)+S(f,de) with S(e,.)=[e=i][.=w]"""
    for j,f in enumerate(E):
        if w in f:
            R[i][j]^=1; R[j][i]^=1
def is_B1(R,E,V):
    n=len(E)
    for i in range(n):
        if R[i][i]!=1: return False
        for j in range(n):
            if i!=j:
                inc=bool(set(E[i])&set(E[j]))
                if (R[i][j]^R[j][i])!=(1 if inc else 0): return False
    # cycles: fundamental cycles of a spanning tree
    adj={}
    par={E[0][0]:None}; todo=[E[0][0]]; tree=set()
    while todo:
        x=todo.pop()
        for k,(p,q) in enumerate(E):
            if x in (p,q):
                y=q if x==p else p
                if y not in par: par[y]=(x,k); todo.append(y); tree.add(k)
    def path(x):
        s=set()
        while par[x]: s^={par[x][1]}; x=par[x][0]
        return s
    cyc=[path(p)^path(q)^{k} for k,(p,q) in enumerate(E) if k not in tree]
    return all(sum(R[i][j] for i in c for j in d)%2==0 for c in cyc for d in cyc)
def crossings(R,E,sel1,sel2):
    s=0
    for i,j in combinations(range(len(E)),2):
        if R[i][j] and not set(E[i])&set(E[j]):
            t=(sel1(E[i]) and sel2(E[j])) or (sel1(E[j]) and sel2(E[i]))
            s+=1 if t else 0
    return s

# ---------- 2. one grid: the spaces of the first and the second kind ----------
class Grid:
    def __init__(s,nA,nB,R,E,rnd):
        s.nA,s.nB,s.R,s.E=nA,nB,R,E
        s.a,s.ah,s.b,s.bh=nA//2,(nA+1)//2,nB//2,(nB+1)//2
        s.k=s.a+s.bh; s.ep=s.ah-s.a
        s.idx={e:i for i,e in enumerate(E)}
        s.zero=nA+nB
        nodes=rnd.sample(range(1,65536),2*(nA+nB))
        s.x,s.y,s.l=nodes[:nA],nodes[nA:nA+nB],nodes[nA+nB:]
        s.al,s.be,s.ga=weights(s.x),weights(s.y),weights(s.l)
        gridedge=lambda e:e[0]<nA and nA<=e[1]<nA+nB
        s.N=crossings(R,E,gridedge,gridedge); s.X=s.N-z(nA)*z(nB)
    def bit(s,p,q,r): return s.R[s.idx[(p,s.nA+q)]][s.idx[(r,s.zero)]]
    def dim(s,side,wf,wt):
        """dim of {f of widths wf with zeros on `side`, orthogonal to tests of widths wt with zeros on the other side}"""
        k=s.k
        if min(wf)<=0: return 0
        mons=lambda w:[(i,j,h) for i in range(w[0]) for j in range(w[1]) for h in range(k)]
        def space(w,zeros):
            M=mons(w); rows=[]
            if zeros=='A':
                for p in range(s.nA):
                    for j in range(w[1]):
                        rows.append([mul(pw(s.x[p],i),pw(s.l[p],h)) if jj==j else 0 for (i,jj,h) in M])
            else:
                for q in range(s.nB):
                    for i in range(w[0]):
                        rows.append([mul(pw(s.y[q],j),pw(s.l[s.nA+q],h)) if ii==i else 0 for (ii,j,h) in M])
            return M,rank_null(rows,len(M),True)[1]
        Mf,Bf=space(wf,side); Mt,Bt=space(wt,'B' if side=='A' else 'A')
        if not Bf: return 0
        pts=[(p,q,r) for p in range(s.nA) for q in range(s.nB) for r in range(s.nA+s.nB) if s.bit(p,q,r)]
        def evals(M,Bs,wgt):
            mv=[[mul(mul(pw(s.x[p],i),pw(s.y[q],j)),pw(s.l[r],h)) for (i,j,h) in M] for (p,q,r) in pts]
            out=[]
            for b in Bs:
                nz=[(t,LOG[c]) for t,c in enumerate(b) if c]
                row=[]
                for u,(p,q,r) in enumerate(pts):
                    acc=0; m=mv[u]
                    for t,lc in nz:
                        if m[t]: acc^=EXP[LOG[m[t]]+lc]
                    if wgt: acc=mul(acc,mul(mul(s.al[p],s.be[q]),s.ga[r]))
                    row.append(acc)
                out.append(row)
            return out
        F=evals(Mf,Bf,True); T=evals(Mt,Bt,False)
        G=[]
        for t in T:
            nz=[(u,LOG[c]) for u,c in enumerate(t) if c]
            row=[]
            for f in F:
                acc=0
                for u,lc in nz:
                    if f[u]: acc^=EXP[LOG[f[u]]+lc]
                row.append(acc)
            G.append(row)
        return len(Bf)-(rank_null(G,len(Bf)) if G else 0)
    def first(s):
        a,ah,b,bh,k=s.a,s.ah,s.b,s.bh,s.k
        sA=[s.dim('A',(ah-l,b-l),(a+l,bh+l)) for l in range(min(a,b)+1)]
        sB=[s.dim('B',(a-l,bh-l),(ah+l,b+l)) for l in range(min(a,b)+1)]
        assert sA[0]-s.ep*b*b==sB[0]-s.ep*a*a          # both grids; the text proves the even case
        return sA[0]-s.ep*b*b,[p+q for p,q in zip(sA[1:],sB[1:])]
    def second(s):
        a,b=s.a,s.b
        return [s.dim(S,(a+1-l,b+1-l),(a+l,b+l)) for l in range(1,min(a,b)+1) for S in 'AB']

def drawing_table(pts,E):
    """table of a straight-line drawing by Lemma 'From drawings to tables'"""
    from math import atan2,pi
    cr=lambda o,a,b:(a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0])
    R=[[0]*len(E) for _ in E]
    for i,e in enumerate(E):
        for j,f in enumerate(E):
            c=set(e)&set(f)
            if i==j: R[i][j]=1
            elif c:
                w=c.pop(); o=pts[w]
                ang=lambda g:(atan2(*(lambda u:(u[1]-o[1],u[0]-o[0]))(pts[g[0] if g[1]==w else g[1]]))-0.0123)%(2*pi)
                R[i][j]=1 if ang(e)<ang(f) else 0
            else:
                p,q=pts[e[0]],pts[e[1]]; u,v=pts[f[0]],pts[f[1]]
                R[i][j]=1 if (cr(p,q,u)>0)!=(cr(p,q,v)>0) and (cr(u,v,p)>0)!=(cr(u,v,q)>0) else 0
    return R

def grids(quick):
    rnd=random.Random(20261229); n=eq=pos=0
    sizes=[(2,2),(2,4),(4,4),(3,3),(3,5),(5,3),(5,5)]+([] if quick else [(4,6),(6,4),(6,6),(5,7),(7,5)])
    for nA,nB in sizes:
        A,B,C,E=edges_grid(nA,nB,1); V=A+B+C
        for trial in range(6 if nA*nB<=25 else 3):
            if trial%3==0:
                pts=[(rnd.random(),rnd.random()) for _ in V]; R=drawing_table(pts,E)
            else:
                R=base_table(E)
                for _ in range(rnd.choice((0,3,10,60))): switch(R,E,rnd.randrange(len(E)),rnd.choice(V))
            assert is_B1(R,E,V)
            g=Grid(nA,nB,R,E,rnd); st,sl=g.first(); cost=st+sum(sl)
            assert cost<=g.X
            if g.ep:
                c2=sum(g.second()); assert c2<=g.X
            n+=1; eq+=cost==g.X; pos+=sum(sl)>0
    print("one grid: %d tables, both inequalities hold; %d equalities in the first one; %d tables with a positive level"%(n,eq,pos))

def free_rule(quick):
    """Lemma (Free rule on the grid): O(P)=0 for monomials with x,s<=|A|-2 and y,t<=|B|-2, for tables with (B1) on K_{A,B} alone."""
    rnd=random.Random(5); cnt=out=0
    for nA,nB in [(2,2),(2,3),(3,3),(3,4)]+([] if quick else [(4,4),(3,5),(5,5)]):
        A,B,C,E=edges_grid(nA,nB,0); V=A+B; idx={e:i for i,e in enumerate(E)}
        for trial in range(3):
            if trial==0:
                pts=[(rnd.random(),rnd.random()) for _ in V]; R=drawing_table(pts,E)
            else:
                R=base_table(E)
                for _ in range(rnd.choice((3,10,40))): switch(R,E,rnd.randrange(len(E)),rnd.choice(V))
            assert is_B1(R,E,V)
            nodes=rnd.sample(range(1,65536),nA+nB); x,y=nodes[:nA],nodes[nA:]; al,be=weights(x),weights(y)
            def O(i,j,k,l):
                acc=0
                for p in range(nA):
                    for q in range(nB):
                        w1=mul(mul(al[p],be[q]),mul(pw(x[p],i),pw(y[q],j)))
                        for p1 in range(nA):
                            for q1 in range(nB):
                                if R[idx[(p,nA+q)]][idx[(p1,nA+q1)]]:
                                    acc^=mul(w1,mul(mul(al[p1],be[q1]),mul(pw(x[p1],k),pw(y[q1],l))))
                return acc
            for i,k in product(range(nA-1),repeat=2):
                for j,l in product(range(nB-1),repeat=2):
                    assert O(i,j,k,l)==0,(nA,nB,i,j,k,l); cnt+=1
            out+=O(nA-1,nB-1,nA-1,nB-1)!=0
    print("free rule on the grid: %d monomials on random tables, all values zero; %d nonzero values outside the range"%(cnt,out))

# ---------- 3. the worked example ----------
EX=[(6,5),(7,3),(0,0),(5,0),(5,1),(2,6),(4,4)]    # a_1,a_2,a_3,b_1,b_2,b_3,0
def example(show=True):
    A,B,C,E=edges_grid(3,3,1); V=A+B+C
    R=drawing_table(EX,E); assert is_B1(R,E,V)
    name=lambda w:'a%d'%(w+1) if w<3 else ('b%d'%(w-2) if w<6 else '0')
    ge=lambda e:e[1]<6; te=lambda e:e[1]==6
    cg=[(e,f) for e,f in combinations(E,2) if ge(e) and ge(f) and not set(e)&set(f) and R[E.index(e)][E.index(f)]]
    mx=[(e,f) for e in E for f in E if ge(e) and te(f) and not set(e)&set(f) and R[E.index(e)][E.index(f)]]
    s=lambda e:name(e[0])+name(e[1])
    res=[]
    for seed in (1,2,3):
        g=Grid(3,3,R,E,random.Random(seed)); st,sl=g.first(); se=g.second()
        # is the constant P=1 in L_A, is Q=1 in L_B, value of c(1,1)
        x,y,al,be=g.x,g.y,g.al,g.be
        bs=lambda p,q,p1:R[E.index((p,3+q))][E.index((p1,6))]
        bt=lambda p,q,q1:R[E.index((p,3+q))][E.index((3+q1,6))]
        def LA(h):
            t=0
            for p,q,p1 in product(range(3),repeat=3):
                if bs(p,q,p1): t^=mul(mul(mul(al[p],be[q]),al[p1]),mul(x[p]^x[p1],pw(y[q],h)))
            return t
        def LB(gx):
            t=0
            for p,q,q1 in product(range(3),repeat=3):
                if bt(p,q,q1): t^=mul(mul(mul(al[p],be[q]),be[q1]),mul(y[q]^y[q1],pw(x[p],gx)))
            return t
        inA=LA(0)==0==LA(1); inB=LB(0)==0==LB(1)
        # rank of the vectors of values of 1, t, x that are in W
        W=[lambda X,Y,S,T:1]+([lambda X,Y,S,T:T] if inA else [])+([lambda X,Y,S,T:X] if inB else [])
        oc=[(e,f) for e,f in cg]+[(f,e) for e,f in cg]
        M=[[w(x[e[0]],y[e[1]-3],x[f[0]],y[f[1]-3]) for e,f in oc] for w in W]
        res.append((g.N,g.X,st,sl,se,inA,inB,len(W),rank_null(M,len(oc))))
    if show:
        print("example: grid crossings",[(s(e),s(f)) for e,f in cg]); print("         mixed crossings",[(s(e),s(f)) for e,f in mx])
        for r in res: print("         N,X,sigma_*,sigma_l,second,P=1 in L_A,Q=1 in L_B,dim W,rank:",r)
    return cg,mx,res

# ---------- 4. the expansions of the two sections on injectivity with a formal functional M ----------
class Formal:
    """Polynomials over F_2 are sets of exponents (x,y,s,t). M is a generic functional: the m_s part of a monomial is a
    symbol if t>=|B|-1 and zero otherwise, the m_t part is a symbol if s>=|A|-1. An identity holds if it is in the span of
    the tests. Random e_i with the stated supports. No crossing zeros are assumed."""
    def __init__(s,a,b,ep,rnd,kind):
        s.a,s.b,s.ep,s.kind=a,b,ep,kind; s.A,s.B=2*a+ep,2*b+ep; s.sym={}
        m=min(a,b)+1; pick=lambda c:{q for q in c if rnd.random()<s.dens(len(c))}
        s.n=m+1; ah,bh=a+ep,b+ep
        if kind=='lift':
            A=[[(x,y,p,t) for x in range(min(ah-1-i,ah-2)+1) for y in range(b-i) for p in range(a) for t in range(bh)
                if x<=ah-2-i or (p==a-1 and t<=bh-2)] for i in range(s.n)]
            B=[[(x,y,p,t) for y in range(min(bh-1-i,bh-2)+1) for x in range(a-i) for t in range(b) for p in range(ah)
                if y<=bh-2-i or (t==b-1 and p<=ah-2)] for i in range(s.n)]
            s.eA=[pick(c) for c in A]; s.eB=[pick(c) for c in B]
        else:
            C=[[(x,y,p,t) for x in range(a-i) for y in range(b-i) for p in range(a) for t in range(b)] for i in range(s.n)]
            s.eA=[pick(c) for c in C]; s.eB=[set() for _ in C]
        s.RA=s.tails(s.eA); s.RB=s.tails(s.eB)
        s.e=[p^q for p,q in zip(s.eA,s.eB)]; s.R=[p^q for p,q in zip(s.RA,s.RB)]
        s.I=set()
        if ep==0:
            h=pick([(x,y,p,t) for x in range(a) for y in range(b) for p in range(a) for t in range(b)]); s.I=h^s.star(h)
        s.basis={}; s.tests()
    @staticmethod
    def dens(n): return min(1.0,12.0/max(n,1))
    @staticmethod
    def star(P): return {(q[2],q[3],q[0],q[1]) for q in P}
    @staticmethod
    def mul(*F):
        out={(0,0,0,0)}
        for P in F:
            new=set()
            for u in out:
                for w in P: new^={(u[0]+w[0],u[1]+w[1],u[2]+w[2],u[3]+w[3])}
            out=new
        return out
    def tails(s,e):
        R=[set() for _ in range(s.n+1)]
        for i in range(s.n-1,-1,-1): R[i]=e[i]^s.mul({(0,0,1,1)},R[i+1])
        return R
    def M(s,*F):
        v=0
        for (x,y,p,t) in s.mul(*F):
            if t>=s.B-1: v^=1<<s.sym.setdefault(('s',x,y,p,t),len(s.sym))
            if p>=s.A-1: v^=1<<s.sym.setdefault(('t',x,y,p,t),len(s.sym))
        return v
    def reduce(s,v):
        while v:
            h=v.bit_length()-1
            if h not in s.basis: return v
            v^=s.basis[h]
        return 0
    def add(s,v):
        v=s.reduce(v)
        if v: s.basis[v.bit_length()-1]=v
    def rel(s,R,xm,ym,sm,tm,smin=0,tmin=0,xmin=0,ymin=0):
        for x in range(xmin,xm+1):
            for y in range(ymin,ym+1):
                for p in range(smin,sm+1):
                    for t in range(tmin,tm+1): s.add(s.M(XI,ETA,R,{(x,y,p,t)}))
    def tests(s):
        a,b=s.a,s.b; ah,bh=a+s.ep,b+s.ep
        for i in range(s.n):
            if s.kind=='even':
                R=s.R[i]                                # even system: (E1), (E2), (E3) for i>=1, no test for i=0
                if i:
                    s.rel(R,a+i-2,b+i-2,a-1,b-1); s.rel(R,a+i-2,b+i-1,a-2,b-1,ymin=b+i-1); s.rel(R,a+i-1,b+i-2,a-1,b-2,xmin=a+i-1)
            elif s.kind=='central': s.rel(s.RA[i],a+i-1,b+i-1,a-1,b-1)
            else:                                       # system of lift type, both parities: eq:testA1 ... eq:mixB
                s.rel(s.RA[i],a+i-1,bh+i-1,ah-2,b-1); s.rel(s.RB[i],ah+i-1,b+i-1,a-1,bh-2)
                if i:
                    s.rel(s.RA[i],a+i-1,bh+i-2,ah-1,b-1,smin=ah-1); s.rel(s.RB[i],ah+i-2,b+i-1,a-1,bh-1,tmin=bh-1)
                    for g in range(i):
                        for h in range(i+1):
                            s.add(s.M(XI,ETA,{(g,h,0,0)},s.RA[i],s.RB[0])); s.add(s.M(XI,ETA,{(h,g,0,0)},s.RB[i],s.RA[0]))
    def zero(s,v): return s.reduce(v)==0
    def shift(s,e,j,tail):
        out=set()
        if tail and j==0: return set(e[0])
        for i in range(j,s.n):
            c=binom(i-1,j-1) if tail else binom(i,j)
            if c%2: out^=s.mul({(i-j,i,0,0)},e[i])
        return out
def binom(n,k):
    from math import comb
    return comb(n,k) if 0<=k<=n else 0
XI={(1,0,0,0),(0,0,1,0)}; ETA={(0,1,0,0),(0,0,0,1)}; YY={(0,1,0,0)}; TT={(0,0,0,1)}; THETA={(1,1,0,0),(0,0,1,1)}
def divide(P,i,k):
    """divide P by (variable i)+(variable k)"""
    P=set(P); Q=set()
    while P:
        u=max(P,key=lambda q:(q[i],q)); assert u[i]>0
        w=list(u); w[i]-=1; w=tuple(w); Q^={w}
        z2=list(w); z2[k]+=1; P^={u}; P^={tuple(z2)}
    return Q
sharp=lambda P:{(q[2],q[1],q[0],q[3]) for q in P}
flat=lambda P:{(q[0],q[3],q[2],q[1]) for q in P}

def formal_odd(F,cnt):
    a,b=F.a,F.b; S=lambda e,j,t:F.shift(e,j,t); J=max(a,b)
    RA=[S(F.RA,j,1) for j in range(2*J+2)]; RB=[S(F.RB,j,1) for j in range(2*J+2)]
    eA=[S(F.eA,j,0) for j in range(2*J+2)]; eB=[S(F.eB,j,0) for j in range(2*J+2)]
    R=[p^q for p,q in zip(RA,RB)]; e=[p^q for p,q in zip(eA,eB)]
    be=[F.mul(YY,p)^F.mul(TT,q) for p,q in zip(eA,eB)]; bR=[F.mul(YY,p)^F.mul(TT,q) for p,q in zip(RA,RB)]
    nab=[divide(p^sharp(p),0,2) for p in be]
    rho=[{(q[0],q[1],0,q[3]) for q in p if q[2]==a} for p in eB]
    pi={(0,q[1],0,q[3]) for q in eA[0] if q[0]==a}
    col=lambda *G:F.M({(0,0,2*a,0)},*G)
    def chk(v,name,nz=None):
        assert F.zero(v),(name,a,b,F.kind); cnt[name]=cnt.get(name,0)+1
        if nz is not None and not F.zero(nz): cnt[name+' (not trivial)']=cnt.get(name+' (not trivial)',0)+1
    st=F.star
    for nu in range(J+1):
        for n1 in range(J+1):
            corner=col(YY,rho[n1],rho[nu])
            if nu==0: corner^=col(YY,{(a-1,0,0,0)},rho[n1],flat(pi))
            chk(F.M(XI,R[n1],nab[nu])^F.M(XI,R[n1+1],be[nu]^st(be[nu]))^corner,'eq:odds4',corner)
            q={(x,y,p,t-1) for (x,y,p,t) in st(bR[nu+1])}
            lhs=F.mul(R[n1+1],st(be[nu])); rhs=F.mul(R[n1+1],st(bR[nu]))^F.mul(R[n1],st(bR[nu+1]))^F.mul(F.mul(ETA,R[n1])^F.mul(YY,e[n1]),q)
            assert lhs==rhs
            chk(F.M(XI,ETA,R[n1],q),'eq:odds8 first')
    for j in range(1,J+1):
        P=[(nu,2*j-1-nu) for nu in range(2*j)]
        sq=F.M(XI,YY,RA[j],RA[j])^F.M(XI,TT,RB[j],RB[j])
        v=0
        for nu,n1 in P: v^=F.M(XI,R[n1+1],be[nu])
        chk(v^F.M(XI,R[0],bR[2*j])^sq,'eq:odds6',sq)
        v=0
        for nu,n1 in P: v^=F.M(XI,YY,e[n1],{(x,y,p,t-1) for (x,y,p,t) in st(bR[nu+1])})
        chk(v^col(YY,{(a-1,0,0,0)},rho[2*j-1],flat(pi)),'eq:odds8 second')
        v=F.M(XI,R[0],bR[2*j])^F.M(XI,R[2*j],st(bR[0]))^F.M(XI,R[0],st(bR[2*j]))
        for nu,n1 in P: v^=F.M(XI,R[n1],nab[nu])
        chk(v^sq,'eq:odds3=eq:odds9',sq)
    # the weighted square: with M(xi J L bR)+M(xi J L* bR*) in place of zero
    get=lambda Rl,i:Rl[i] if i<len(Rl) else set()
    Jp=F.R[0]^st(F.R[0]); bold=lambda p,q:F.mul(YY,p)^F.mul(TT,q)
    for i in range(1,min(a,b)+1):
        for mu,nu in product(range(i),repeat=2):
            L={(2*mu,2*nu,0,0)}; Ls=st(L); N=2*i
            Phi=lambda i1,E:F.M(XI,get(F.R,i1),E)
            v=F.M(XI,Jp,L,bold(get(F.RA,N),get(F.RB,N)))^F.M(XI,Jp,Ls,st(bold(get(F.RA,N),get(F.RB,N))))
            sq=F.M(XI,YY,L,F.RA[i],F.RA[i])^F.M(XI,TT,L,F.RB[i],F.RB[i]); v^=sq
            r0=lambda g:{(q[0],q[1],0,q[3]) for q in get(F.eB,g) if q[2]==a}
            def use(i1,E):
                nonlocal v
                for q in E:                                             # item 2 of the lemma
                    d=2*a-2+i1-q[0]-q[2]; tot=q[1]+q[3]
                    assert q[0]<=a+i1-1 and q[2]<=a-1 and d>=max(1,2*i-2*mu-1) and q[1]<=b+i1-1 and q[3]<=b and 2*nu<=tot<=2*b+i1-2
                    assert nu<i-1 or tot>=i1 or (tot==i1-1 and i1>=2*i-1)
                v^=Phi(i1,E)
            for i1 in range(1,N+1):
                g=N-i1; use(i1,F.mul(L,bold(get(F.eA,g),get(F.eB,g))^F.mul({(0,0,a,1)},r0(g))))
            for i1 in range(0,N): use(i1,F.mul(L,{(0,0,a-1,0)},r0(N-1-i1)))
            for d in range(F.n):
                for E1 in st(F.mul({(0,0,d,d)},bold(F.eA[d],F.eB[d]))):
                    d1=d if E1[2]<=a-1-d else d-1
                    use(N+d1,F.mul(L,{(0,0,d1,d1)},{E1}))
                for E1 in st(F.mul({(0,0,d,d)},bold(get(F.eA,N+d),get(F.eB,N+d)))): use(d+1,F.mul(Ls,{(0,0,d+1,d+1)},{E1}))
            chk(v,'lem:oddsquare',sq)
def formal_even(F,cnt):
    a,b=F.a,F.b; J=max(a,b); st=F.star
    R=[F.shift(F.R,j,1) for j in range(2*J+2)]; e=[F.shift(F.e,j,0) for j in range(2*J+2)]
    def chk(v,name,nz=None):
        assert F.zero(v),(name,a,b); cnt[name]=cnt.get(name,0)+1
        if nz is not None and not F.zero(nz): cnt[name+' (not trivial)']=cnt.get(name+' (not trivial)',0)+1
    for j in range(2*J):                                                # Taylor tails: R<j> = e<j> + (theta/y) R<j+1>, R<0> = R_0
        assert F.mul(YY,R[j])==F.mul(YY,e[j])^F.mul(THETA,R[j+1]); cnt['eq:recursion']=cnt.get('eq:recursion',0)+1
    for j in range(1,J+1):                                              # Lemma (Splits and index steps), 2, for j>=1
        for g,g1,h in product(range(a-1),range(a-1),range(2*b)):
            E={(g,min(h,b-1),g1,h-min(h,b-1))}
            chk(F.M(XI,R[j],E)^F.M(XI,R[j+1],XI,E),'lem:evshift, 2')
    for j,j1 in product(range(1,J+1),repeat=2): chk(F.M(XI,ETA,R[j],st(R[j1])),'lem:evshift, 3')
    for j in range(1,J+1):
        v=F.M(XI,TT,R[0],R[2*j])^F.M(XI,TT,R[2*j],st(R[0]))^F.M(XI,YY,R[0],st(R[2*j]))
        for nu in range(2*j): v^=F.M(XI,TT,R[2*j-nu],e[nu])^F.M(XI,TT,R[2*j-nu],st(e[nu]))
        sq=F.M(XI,TT,R[j],R[j]); chk(v^sq,'eq:evs3=eq:evs4',sq)
    get=lambda Rl,i:Rl[i] if i<len(Rl) else set()
    Jp=F.R[0]^st(F.R[0])^F.I
    for i in range(1,min(a,b)+1):
        for mu,nu in product(range(i),repeat=2):
            L={(2*mu,2*nu,0,0)}; Ls=st(L); N=2*i
            v=F.M(XI,TT,L,Jp,get(F.R,N))^F.M(XI,YY,Ls,Jp,st(get(F.R,N))); sq=F.M(XI,TT,L,F.R[i],F.R[i]); v^=sq
            def use(i1,E):
                nonlocal v
                for q in E:
                    d=2*a-2+i1-q[0]-q[2]; tot=q[1]+q[3]
                    assert q[0]<=a+i1-2 and q[2]<=a-1 and d>=2*i-2*mu and q[1]<=b+i1-1 and q[3]<=b and tot<=2*b+i1-2
                    assert tot>=i1+1 or tot>=2*nu+1+max(0,i1-2*i)
                v^=F.M(XI,get(F.R,i1),E)
            for i1 in range(1,N+1): use(i1,F.mul(TT,L,get(F.e,N-i1)))
            for d in range(F.n):
                for E1 in st(F.mul({(0,0,d,d)},F.e[d])): use(N+d,F.mul(TT,L,{(0,0,d,d)},{E1}))
                for E1 in st(F.mul({(0,0,d,d)},get(F.e,N+d))): use(d+1,F.mul(YY,Ls,{(0,0,d+1,d+1)},{E1}))
            use(N,F.mul(TT,L,F.I)); chk(v,'lem:evsquare',sq)
def formal_even_lift(F,cnt):
    """A system of lift type on an even grid: Lemma (Systems of lift type on an even grid) and
    Lemma (From the index zero to the first Taylor tail), parts 1 and 2."""
    a,b=F.a,F.b
    def chk(v,name):
        assert F.zero(v),(name,a,b); cnt[name]=cnt.get(name,0)+1
    for i in range(1,F.n):
        for R in (F.RA[i],F.RB[i]):
            for x,y,p,t in product(range(a+i),range(b+i),range(a),range(b)):
                E1=x<=a+i-2 and y<=b+i-2; E2=x<=a+i-2 and y==b+i-1 and p<=a-2; E3=x==a+i-1 and y<=b+i-2 and t<=b-2
                if E1 or E2 or E3: chk(F.M(XI,ETA,R,{(x,y,p,t)}),'lem:evraw')
    R1A,R1B=F.shift(F.RA,1,1),F.shift(F.RB,1,1)
    for g,g1,h in product(range(a-1),range(a-1),range(2*b)):
        EA={(g,min(h,b-1),g1,h-min(h,b-1))}; EB={(g,min(h,b),g1,h-min(h,b))}
        chk(F.M(XI,F.RA[0],EA)^F.M(XI,R1A,XI,EA),'lem:evshift0, 1')
        chk(F.M(XI,F.RB[0],EB)^F.M(XI,R1B,XI,EA),'lem:evshift0, 2')
def formal(quick):
    rnd=random.Random(7); co,cc,ce,cl={},{},{},{}
    for a,b in [(1,1),(1,2),(2,1),(2,2)]+([] if quick else [(2,3),(3,2),(3,3),(4,3),(3,4)]):
        for _ in range(2 if quick else 8):
            formal_odd(Formal(a,b,1,rnd,'lift'),co); formal_odd(Formal(a,b,1,rnd,'central'),cc); formal_even(Formal(a,b,0,rnd,'even'),ce)
            formal_even_lift(Formal(a,b,0,rnd,'lift'),cl)
    for n,c in (('odd grid, lift type',co),('odd grid, central',cc),('even grid, even system',ce),('even grid, lift type',cl)): print("formal,",n+":",c)

# ---------- 5. straight-line drawings (Proposition (Upper bound), Corollary (K_{1,1,m,n})) and drawings that are not good (Lemma (From drawings to tables)) ----------
def tri_edges(l,m,n):
    A,B,C=range(l),range(l,l+m),range(l+m,l+m+n)
    return [(p,q) for P,Q in ((A,B),(A,C),(B,C)) for p in P for q in Q],list(range(l+m+n))
def orient(o,p,q): return (p[0]-o[0])*(q[1]-o[1])-(p[1]-o[1])*(q[0]-o[0])
def seg_cross(p,q,u,v):
    a,b,c,d=orient(p,q,u),orient(p,q,v),orient(u,v,p),orient(u,v,q); assert a and b and c and d
    return (a>0)!=(b>0) and (c>0)!=(d>0)
def straight(N=6,scale=10**6):
    f=[(1,0),(0,1),(-1,-1)]; rnd=random.Random(3); cnt=0
    for l,m,n in product(range(1,N+1),repeat=3):
        if not l<=m<=n: continue
        pts=[]
        for part,size in enumerate((l,m,n)):
            for mult,num in ((4,(size+1)//2),(-1,size//2)):
                for d in rnd.sample(range(-2000,2001),num): pts.append(tuple(c*(mult*scale+d) for c in f[part]))
        E,V=tri_edges(l,m,n); w=0
        for e,g in combinations(E,2):
            if not set(e)&set(g): w+=seg_cross(pts[e[0]],pts[e[1]],pts[g[0]],pts[g[1]])
            else:
                o=(set(e)&set(g)).pop(); p,q=[pts[(set(h)-{o}).pop()] for h in (e,g)]
                assert orient(pts[o],p,q) or (p[0]-pts[o][0])*(q[0]-pts[o][0])+(p[1]-pts[o][1])*(q[1]-pts[o][1])<0
        assert w==H(l,m,n),(l,m,n,w); cnt+=1
    print("straight-line drawings: %d triples with exactly H crossings"%cnt)
def four_parts(N=6,scale=10**6):
    """Corollary (K_{1,1,m,n}), upper bound: the drawing of K_{2,m,n} with the segment between the two points of the first part."""
    f=[(1,0),(0,1),(-1,-1)]; rnd=random.Random(4); cnt=0
    for m,n in product(range(1,N+1),repeat=2):
        pts=[]
        for part,size in enumerate((2,m,n)):
            for mult,num in ((4,(size+1)//2),(-1,size//2)):
                for d in rnd.sample(range(-2000,2001),num): pts.append(tuple(c*(mult*scale+d) for c in f[part]))
        E,V=tri_edges(2,m,n); w=0
        for e,g in combinations(E,2):
            if not set(e)&set(g): w+=seg_cross(pts[e[0]],pts[e[1]],pts[g[0]],pts[g[1]])
        assert w==H(2,m,n)
        extra=sum(seg_cross(pts[0],pts[1],pts[e[0]],pts[e[1]]) for e in E if not set(e)&{0,1})
        assert extra==(m//2)*(n//2) and w+extra==z(m+2)*z(n+2)-m*n+(m//2)*(n//2); cnt+=1
    print("four parts: %d drawings of K_{1,1,m,n} with the stated number of crossings"%cnt)
def bent(quick):
    from math import atan2,pi
    rnd=random.Random(11); num=inc=mult=0
    for l,m,n in [(1,2,3),(2,2,3),(3,3,1),(2,3,3),(3,3,3)]+([] if quick else [(2,4,3),(4,4,1),(3,3,4)]):
        for _ in range(4 if quick else 15):
            E,V=tri_edges(l,m,n); pts=[(rnd.random(),rnd.random()) for _ in V]
            # each edge is a simple polygonal arc with three inner corners
            arcs=[]
            for (p,q) in E:
                while True:
                    a=[pts[p]]+[(rnd.random(),rnd.random()) for _ in range(3)]+[pts[q]]
                    sg=list(zip(a,a[1:]))
                    if not any(seg_cross(*sg[i],*sg[j]) for i in range(4) for j in range(i+2,4)): break
                arcs.append(a)
            R=[[0]*len(E) for _ in E]
            for i,j in combinations(range(len(E)),2):
                c=0; com=set(E[i])&set(E[j]); w=com.pop() if com else None
                for s1 in zip(arcs[i],arcs[i][1:]):
                    for s2 in zip(arcs[j],arcs[j][1:]):
                        if w is not None and pts[w] in s1 and pts[w] in s2: continue
                        c+=seg_cross(*s1,*s2)
                R[i][j]=R[j][i]=c%2
                if w is None: mult+=c>=2
                else:
                    inc+=c>0; o=pts[w]
                    ang=lambda k:(atan2(*(lambda u:(u[1]-o[1],u[0]-o[0]))(arcs[k][1] if E[k][0]==w else arcs[k][-2]))-0.0123)%(2*pi)
                    if ang(i)<ang(j): R[i][j]^=1
                    else: R[j][i]^=1
            for i in range(len(E)): R[i][i]=1
            assert is_B1(R,E,V)
            odd=sum(R[i][j] for i,j in combinations(range(len(E)),2) if not set(E[i])&set(E[j]))
            assert odd>=H(l,m,n); num+=1
    print("bent drawings: %d; (B1) holds; %d crossing pairs with a common end, %d disjoint pairs that cross more than once"%(num,inc,mult))

if __name__=="__main__":
    quick=len(sys.argv)>1
    arithmetic(12 if quick else 24); ranges(4 if quick else 9); example(); free_rule(quick); grids(quick); formal(quick); straight(4 if quick else 6)
    four_parts(4 if quick else 6); bent(quick)
