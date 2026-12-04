```python
import os
for k in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"

import math, time, itertools, random
from fractions import Fraction as F
import numpy as np
import sympy as sp
from scipy.linalg import qr
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

def det(x,y): return x[0]*y[1]-x[1]*y[0]
def sub(x,y): return (x[0]-y[0],x[1]-y[1])
def at(x,d,t): return (x[0]+t*d[0],x[1]+t*d[1])
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def hull(pts):
    pts=sorted(set(pts))
    def chain(p):
        s=[]
        for x in p:
            while len(s)>=2 and det(sub(s[-1],s[-2]),sub(x,s[-1]))<=0: s.pop()
            s.append(x)
        return s[:-1]
    return chain(pts)+chain(pts[::-1])

class IrrationalSite(Exception): pass
def interior_roots(a,b,c):
    if not a:
        return [-c/b] if b and 0 < -c/b < 1 else []
    D=b*b-4*a*c
    if D<0: return []
    i,j=math.isqrt(D.numerator),math.isqrt(D.denominator)
    if i*i==D.numerator and j*j==D.denominator:
        return [t for t in {(-b+F(i,j))/(2*a),(-b-F(i,j))/(2*a)} if 0<t<1]
    vals=[c,a+b+c]
    t=-b/(2*a)
    if 0<t<1: vals.append((a*t+b)*t+c)
    if min(vals)<0<max(vals): raise IrrationalSite
    return []

def sites(V,r):
    S=set(V); off={(F(0),F(0))}; samples=[]
    sides=[(a,sub(b,a)) for a,b in zip(V,V[1:]+V[:1])]
    def load(x): return (x[0],r*x[1])
    for a,d in sides:
        for c,h in ((a[0],d[0]),(a[1],d[1]),(det(d,load(a)),det(d,load(d)))):
            if h and 0<-c/h<1: S.add(at(a,d,-c/h))
        for h in V:
            A=det(d,load(d))
            B=det(d,load(a))+det(sub(a,h),load(d))
            C=det(sub(a,h),load(a))
            S.update(at(a,d,t) for t in interior_roots(A,B,C))
        samples.extend(at(a,d,F(k,5)) for k in range(1,5))
        off.add(tuple(z*F(2,3) for z in a))
        off.add(tuple((2*a[k]+d[k])/3 for k in (0,1)))
    off.update(samples)
    for x in samples:
        e=tuple(-z for z in load(x))
        for a,d in sides:
            D=det(e,d)
            if D and det(sub(a,x),d)/D>0:
                t=det(sub(a,x),e)/D
                if 0<t<1: off.add(at(a,d,t))
    # Insert another site in every gap of each exact side dictionary.
    for a,d in sides:
        k=int(d[0]==0)
        ts=sorted((x[k]-a[k])/d[k] for x in S if det(sub(x,a),d)==0)
        off.update(at(a,d,(t+s)/2) for t,s in zip(ts,ts[1:]))
    return sorted(S), sorted(S)+sorted(off-S)

class LP:
    def __init__(self,X,r):
        self.X=X; self.r=r; n=self.n=len(X)
        self.edges=list(itertools.combinations(range(n),2))
        self.q=[(u*u,v*v) for u,v in X]
        self.cols=[{2*i:-u,2*i+1:-r*v,2*n:F(1)} for i,(u,v) in enumerate(X)]
        for i,j in self.edges:
            u,v=sub(X[i],X[j])
            self.cols.append({2*i:u,2*j:-u,2*i+1:v,2*j+1:-v})
        rows=[]; cols=[]; vals=[]
        for j,c in enumerate(self.cols):
            for i,v in c.items():
                if v: rows.append(i); cols.append(j); vals.append(float(v))
        self.M=coo_matrix((vals,(rows,cols)),shape=(2*n+1,len(self.cols))).tocsc()
        self.c=np.zeros(len(self.cols)); self.b=np.r_[np.zeros(2*n),1.]
        self.cache={}
    def opt(self,w):
        if w not in self.cache:
            self.c[:self.n]=[-float(dot(q,w)) for q in self.q]
            z=linprog(self.c,A_eq=self.M,b_eq=self.b,method="highs-ds",
                      options={"primal_feasibility_tolerance":1e-9,
                               "dual_feasibility_tolerance":1e-9})
            if not z.success: raise ArithmeticError(z.message)
            self.cache[w]=z
        return self.cache[w]
    def primal(self,w):
        z=self.opt(w); I=np.flatnonzero(z.x>1e-10).tolist()
        eq=sorted(set().union(*(self.cols[j].keys() for j in I)))
        M=sp.Matrix([[self.cols[j].get(i,0) for j in I] for i in eq])
        b=sp.Matrix([int(i==2*self.n) for i in eq])
        s,par=M.gauss_jordan_solve(b)
        if par.rows: raise ArithmeticError("non-basic primal")
        s=list(map(F,s))
        assert min(s)>=0 and M*sp.Matrix(s)==b
        p=dict(zip(I,s))
        return tuple(sum(p.get(i,0)*q[k] for i,q in enumerate(self.q)) for k in (0,1)),p
    def dual(self,w,C):
        # y consists of minus the monotone field and minus the bound.
        z=self.opt(w); y0=z.eqlin.marginals.copy(); n=self.n; m=2*n+1
        rhs=[-dot(w,q) for q in self.q]+[F(0)]*len(self.edges)
        def ok(y):
            return y[-1]==-C and all(sum(v*y[i] for i,v in c.items())<=b
                                      for c,b in zip(self.cols,rhs))
        for den in (10000,10**7):
            y=[F(float(v)).limit_denominator(den) for v in y0]
            y[-1]=-C
            if ok(y): return True
        # Recover an exact point on the floating dual's active face. QR only
        # selects equations: the reconstructed result must pass every inequality.
        slack=np.asarray([float(t) for t in rhs])-self.M.T@y0
        for tol in (2e-8,4e-10):
            eq=[({m-1:F(1)},-C)]
            eq.extend((self.cols[j],rhs[j]) for j in np.flatnonzero(abs(slack)<tol))
            eq.extend(({j:F(1)},F(0)) for j in range(m-1) if abs(y0[j])<1e-10)
            A=np.zeros((len(eq),m))
            for k,(row,b) in enumerate(eq):
                for i,v in row.items(): A[k,i]=float(v)
            norms=np.linalg.norm(A,axis=1)
            _,R,perm=qr((A/np.maximum(norms,1e-30)[:,None]).T,pivoting=True,mode="economic")
            rank=int(np.sum(abs(np.diag(R))>2e-10))
            picked=[eq[k] for k in perm[:rank]]
            if rank<m:
                B=A[perm[:rank]]
                _,_,piv=qr(B,pivoting=True,mode="economic")
                picked += [({int(j):F(1)},F(float(y0[j])).limit_denominator(10**7))
                           for j in piv[rank:]]
            D=sp.polys.matrices.DomainMatrix.from_list_sympy(
                m,m+1,[[row.get(i,0) for i in range(m)]+[b] for row,b in picked])
            E,div,piv=D.rref_den()
            if piv!=tuple(range(m)): continue
            U=E.to_Matrix()
            y=[F(U[i,m])/F(U[i,i]) for i in range(m)]
            if ok(y): return True
        return False

def frontier(M):
    W=[(F(0),F(1)),(F(1),F(0))]
    p,q=[M.primal(w)[0] for w in W]
    endpoints={p,q}; bounds={W[0]:p[1],W[1]:q[0]}; todo=[(p,q)]
    while todo:
        p,q=todo.pop()
        v=(p[1]-q[1],q[0]-p[0])
        if min(v)<=0: continue
        w=tuple(z/sum(v) for z in v)
        s=M.primal(w)[0]; C=dot(w,p)
        if dot(w,s)>C:
            if s in endpoints: raise ArithmeticError("duplicate frontier split")
            endpoints.add(s); todo.extend(((p,s),(s,q)))
        elif dot(w,s)==C: bounds[w]=C
        else: raise ArithmeticError("inexact support basis")
    return sorted(endpoints),bounds

rng=random.Random(741282)
rates=list(map(F,["3/2","2","5/2","3","4","5","7","12"]))
def case(k):
    r=rng.choice(rates); a=rng.randrange(1,6); b=rng.randrange(1,6)
    H=rng.randrange(1,5)
    V=[(-a,H),(b,H),(0,-(r-1)*H)]
    if k%4>0:
        V.append((rng.choice([-1,1])*rng.randrange(1,9),-rng.randrange(1,9)))
    if k%7 in (3,4):
        # Vertical-side degeneration: x=a and hub x=a(1-1/r), v=0.
        V=[(H,-a),(H,b),(H*(1-1/r),0),(-rng.randrange(1,9),rng.randrange(-7,8))]
    if k%7>=5:
        V=[tuple(rng.randrange(-6,7) for _ in (0,1)) for j in range(3+k%2)]
    V=hull([tuple(map(F,x)) for x in V])
    if len(V)<3 or not all(det(a,b)>0 for a,b in zip(V,V[1:]+V[:1])): return None
    return V,r

start=time.monotonic(); sampled=irr=plain=failed=cert=0; good=[]; hits=[]
while time.monotonic()-start<210 and cert<32 and not hits:
    sampled+=1; data=case(sampled)
    if data is None: continue
    V,r=data
    try: S,X=sites(V,r)
    except IrrationalSite:
        irr+=1; continue
    M=LP(S,r)
    try: P,bounds=frontier(M)
    except (ValueError,ArithmeticError): failed+=1; continue
    if not (len(bounds)>=4 or (len(bounds)==3 and all(min(p)>0 for p in P))):
        plain+=1; continue
    T=LP(X,r); passed=True
    for w,C in bounds.items():
        z=T.opt(w)
        if -z.fun>float(C)+1e-8:
            q,design=T.primal(w)
            if dot(w,q)>C and M.dual(w,C):
                hits.append((V,r,w,C,q,[(X[i],v) for i,v in design.items() if i<T.n],
                             [(T.edges[i-T.n],v) for i,v in design.items() if i>=T.n]))
                break
        if not T.dual(w,C):
            failed+=1; passed=False; break
    if passed and not hits:
        cert+=1
        good.append((len(bounds),len(X)-len(S),str(r),[tuple(map(str,x)) for x in V],
                     len(S),[tuple(map(str,p)) for p in P],
                     [(tuple(map(str,w)),str(C)) for w,C in bounds.items()]))
print("sampled, irrational dictionary, simple frontier skipped, reconstruction failures, exact matches:",
      sampled,irr,plain,failed,cert)
print("exact full-enlargement bounds verified:",sum(g[0] for g in good))
print("three examples (normals, added sites, rate, polygon, |S|, frontier points, certified inequalities):")
for g in sorted(good,reverse=True)[:3]: print(g)
print("certified strict gaps:",hits)
```
