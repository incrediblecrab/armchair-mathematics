```python
import os
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"): os.environ[k]="1"
import itertools, math, random, time
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

def det(x,y): return x[0]*y[1]-x[1]*y[0]
def sub(x,y): return tuple(a-b for a,b in zip(x,y))
def pt(a,d,t): return tuple(x+t*y for x,y in zip(a,d))
def hull(P):
    P=sorted(set(P))
    def half(seq):
        s=[]
        for x in seq:
            while len(s)>1 and det(sub(s[-1],s[-2]),sub(x,s[-1]))<=0: s.pop()
            s.append(x)
        return s[:-1]
    return half(P)+half(P[::-1])

def sites(V,r):
    S=set(V)
    def load(x): return (x[0],r*x[1])
    for a,b in zip(V,V[1:]+V[:1]):
        d=sub(b,a)
        def ins(t):
            if 0<t<1: S.add(pt(a,d,t))
        for c,h in ((a[0],d[0]),(a[1],d[1]),(det(d,load(a)),det(d,load(d)))):
            if h: ins(-c/h)
        for h in V:
            A=det(d,load(d)); B=det(d,load(a))+det(sub(a,h),load(d)); C=det(sub(a,h),load(a))
            if not A:
                if B: ins(-C/B)
                continue
            D=B*B-4*A*C
            if D<0: continue
            i,j=math.isqrt(D.numerator),math.isqrt(D.denominator)
            if i*i==D.numerator and j*j==D.denominator:
                ins((-B+F(i,j))/(2*A)); ins((-B-F(i,j))/(2*A))
            else:
                vals=[C,A+B+C]; t=-B/(2*A)
                if 0<t<1: vals.append((A*t+B)*t+C)
                if min(vals)<0<max(vals): return None
    return sorted(S)

class LP:
    def __init__(self,S,r):
        self.S=S; self.r=r; self.n=n=len(S); x=np.array(S,float)
        i,j=self.edges=np.triu_indices(n,1); z=np.arange(n); e=n+np.arange(len(i))
        self.q=x*x
        rows=[2*z,2*z+1,z*0+2*n];cols=[z,z,z];vals=[-x[:,0],-float(r)*x[:,1],np.ones(n)]
        for k in (0,1):
            t=x[i,k]-x[j,k]
            rows.extend([2*i+k,2*j+k]); cols.extend([e,e]); vals.extend([t,-t])
        self.M=coo_matrix((np.concatenate(vals),(np.concatenate(rows),np.concatenate(cols))),
                          shape=(2*n+1,n+len(i))).tocsc()
        self.c=np.zeros(n+len(i)); self.b=np.r_[np.zeros(2*n),1.]
        self.E=np.vstack((np.ones(n),x.T,x[:,0]*x[:,1]))
    def opt(self,w):
        w=np.array(w,float)
        self.c[:self.n]=-self.q@w
        z=linprog(self.c,A_eq=self.M,b_eq=self.b,method="highs-ds",
                  options={"primal_feasibility_tolerance":1e-9,"dual_feasibility_tolerance":1e-9})
        if not z.success: raise ArithmeticError(z.message)
        return z.x[:self.n]@self.q,z
    def static(self,w):
        z=linprog(-self.q@w,A_eq=self.E,b_eq=[1,0,0,0],method="highs")
        if not z.success: raise ArithmeticError(z.message)
        return -z.fun

def normals(M):
    u=np.array([1.,0.]); v=1-u
    p=M.opt(v)[0]; q=M.opt(u)[0]
    W=[(v,p),(u,q)]; todo=[(p,q)]
    while todo:
        p,q=todo.pop(); w=np.array([p[1]-q[1],q[0]-p[0]])
        if min(w)<=1e-8: continue
        w/=sum(w); s=M.opt(w)[0]
        if w@(s-(p+q)/2)>1e-8: todo.extend(((p,s),(s,q)))
        else: W.append((w,s))
        if len(todo)+len(W)>100: raise ArithmeticError("recursion")
    return W

def enrich(V,S,r):
    X=set(S)|{(F(0),F(0))}
    for a,b in zip(V,V[1:]+V[:1]):
        d=sub(b,a); k=int(d[0]==0)
        ts=sorted((x[k]-a[k])/d[k] for x in S if det(sub(x,a),d)==0)
        xs=[pt(a,d,(t+s)/2) for t,s in zip(ts,ts[1:])]
        xs.extend(pt(a,d,F(i,7)) for i in range(1,7))
        for x in xs:
            X.add(x)
            h=x
            # A rational inward load path from each sampled boundary point.
            for l in range(3):
                h=pt(h,(-h[0],-r*h[1]),F(1,3)/r)
                if any(det(sub(b,a),sub(h,a))<0 for a,b in zip(V,V[1:]+V[:1])): break
                X.add(h)
    return sorted(X)

def example(k,rng):
    a,b,c,d=[rng.randrange(1,8) for _ in range(4)]
    if k%4==0:
        P=[(-a,0),(0,-b),(c,0),(rng.randrange(-9,10),d)]
    elif k%4==1:
        P=[(-a,-b),(c,-b),(c,d),(rng.randrange(-9,10),rng.randrange(-6,8))]
    elif k%4==2:
        P=[(-a,0),(0,-b),(c,d),(rng.randrange(-9,10),d)]
    else:
        P=[(-a,-b),(c,-b),(rng.randrange(-5,6),d)]
    V=hull([tuple(map(F,x)) for x in P])
    if len(V)!=len(P) or min(det(a,b) for a,b in zip(V,V[1:]+V[:1]))<=0: return
    return V

def strings(V): return [tuple(map(str,x)) for x in V]
rng=random.Random(874220)
start=time.monotonic(); trials=rational=active=0; best=[]; gaps=[]
while time.monotonic()-start<180 and trials<120000:
    trials+=1; V=example(trials,rng)
    if not V: continue
    r=F(rng.choice(["3/2","2","5/2","3","4","5","6","8","12"]))
    S=sites(V,r)
    if S is None: continue
    rational+=1
    try:
        M=LP(S,r)
        W=normals(M)
        losses=[M.static(w)-w@p for w,p in W]
    except ArithmeticError: continue
    if max(losses)<1e-5 or len(W)<3: continue
    active+=1
    score=(sum(x>1e-5 for x in losses),len(W),-len(S),
           -max(x.denominator for p in S for x in p),round(max(losses),3))
    if len(best)>=4 and score<=best[-1][0]: continue
    X=enrich(V,S,r); T=LP(X,r)
    support=[]
    for w,p in W:
        q,z=T.opt(w)
        if w@(q-p)>1e-7: gaps.append((strings(V),str(r),w,p,q))
        z=M.opt(w)[1]; I=np.flatnonzero(z.x[:M.n]>1e-8)
        support.append((w.round(10).tolist(),p.round(10).tolist(),I.tolist()))
    rec=(score,strings(V),str(r),strings(S),len(X),support)
    if any((v[1],v[2])==(rec[1],rec[2]) for v in best): continue
    best.append(rec); best.sort(key=lambda t:t[0],reverse=True); best=best[:4]
print("sampled, rational dictionaries, kinetically constrained:",trials,rational,active)
print("simple rational cases for exact full-frontier certification (score,V,r,S,|X|,normal/moments/active indices):")
for row in best: print(row)
print("numerical strict gaps on selected enlarged sets:",gaps)
```
