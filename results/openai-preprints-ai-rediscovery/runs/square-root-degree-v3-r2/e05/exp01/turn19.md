```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"
from itertools import product
from math import comb, lcm
from functools import lru_cache
from time import monotonic
from collections import Counter
import numpy as np
from scipy.optimize import linprog

start = monotonic()
def C(n,k):
    return comb(int(n),int(k)) if 0 <= k <= n else 0

def split(k):
    return [(i,j,k-i-j) for i in range(k+1) for j in range(k-i+1)]

@lru_cache(None)
def score(w,b,o):
    return sum(C(7-w,i)*max(0,o-b-i) for i in range(8-w))

@lru_cache(None)
def reductions(n):
    rows = []
    for k in range(1,n-6):
        for h,o in product(range(k+1),(3,4)):
            fixed = [0]*4
            fold = [0]*4
            for b in range(4):
                for i,j in product(range(b+1),range(8-b)):
                    f=k-i-j
                    a=C(b,i)*C(7-b,j)*C(n-7,f)
                    if not a: continue
                    u,v=C(f,h-i),C(f,h-j)
                    fixed[b]+=a*u*score(7-i-j,b-i,o)
                    fold[b]+=a*((u*score(8-i-j,b-i+1,o)+v*score(8-i-j,b-i,o))
                                if i+j else u*score(7,b,o))
            cap=(52 if o==3 else 116)*C(n,k)*C(k,h)
            rows.append((fixed,cap))
            if k>=2: rows.append((fold,cap))
    return rows

R=[]
for z,v,e in product(range(2),range(14),range(53)):
    if 3*z+2*v+e>52: continue
    for s in range(117,121):
        t=s-4*z-3*v-2*e
        if not 0<=t<=119: continue
        M=z,v,e,t
        if sum(M)<=64 or s-117>=min(4-b for b,m in enumerate(M) if m): continue
        for n in range(7,37):
            if C(n,2)*(s-116)>-63*z-12*v+7*e+6*t: break
            if any(sum(m*C(n-7,j-b) for b,m in enumerate(M))>C(n,j) for j in range(n+1)): continue
            if all(sum(a*m for a,m in zip(row,M))<=d for row,d in reductions(n)):
                R.append((n,M))
assert len(R)==1396
print("starting:",len(R),"arity/profile pairs",len({M for n,M in R}),"profiles",flush=True)

def transpose(t):
    return tuple(t[3*i+j] for j in range(3) for i in range(3))

# Count (X,Y) with given weights and intersection and with one specified
# family member hit at X and the other at Y. All counts <= 4^(n-7).
def point_poly(t):
    A=np.ones((1,1,1),dtype=np.int64)
    for i,j in product(range(3),repeat=2):
        steps=[(a,b,a*b) for a,b in product((0,1),repeat=2)
               if (i==2 or a==1-i) and (j==2 or b==1-j)]
        ds=tuple(max(q[k] for q in steps) for k in range(3))
        for _ in range(t[3*i+j]):
            a,b,c=A.shape
            B=np.zeros((a+ds[0],b+ds[1],c+ds[2]),dtype=np.int64)
            for x,y,z in steps:B[x:x+a,y:y+b,z:z+c]+=A
            A=B
    return A

class Model:
    def __init__(self,n,active):
        self.n=n; self.A=active
        self.O=[]; self.Z=[]; self.J=[]; self.K=[]
        self.F=[]; self.L=[]
        ks=[(a,b,h) for b in range(n+1) for a in range(b+1)
            for h in range(max(0,a+b-n),a+1)]
        self.ks=np.array(ks).T
        self.D=[C(n,a)*C(a,h)*C(n-a,b-h) for a,b,h in ks]
        self.FD=n*(n-1)
        # A free flag is a pair of distinct ordered coordinates. A feature
        # records their two statuses in a member, together with its width type.
        feat=[(r,i,j) for r in active for i,j in product(range(3),repeat=2)
              if (r,7-r,n-7)[i]*((r,7-r,n-7)[j]-int(i==j))>0]
        self.mar=np.array([(r,7-r,n-7)[i]*((r,7-r,n-7)[j]-int(i==j)) for r,i,j in feat])
        self.fr=np.array([r for r,i,j in feat]); N=len(feat)
        for r,c in product(active,repeat=2):
            for p,q in product(split(c),split(7-c)):
                f=tuple(s-i-j for s,i,j in zip((r,7-r,n-7),p,q))
                if min(f)<0:continue
                t=tuple(y for u in zip(p,q,f) for y in u)
                diag=not any(t[i] for i in (1,2,3,5,6,7))
                key=r,c,t; rev=c,r,transpose(t)
                if rev<key or not(diag or t[1]+t[3]):continue
                O=[key] if key==rev else [key,rev]
                self.O.append(O)
                J=np.zeros((N,N),dtype=np.int64)
                for a,i,j in feat:
                    if a!=r:continue
                    for b,k,l in feat:
                        if b!=c:continue
                        J[feat.index((a,i,j)),feat.index((b,k,l))]=t[3*i+k]*(t[3*j+l]-int(i==j and k==l))
                assert J.sum()==self.FD
                self.J.append(J)
                h=np.sqrt(np.outer(self.mar,self.mar))
                base=J/h-h/self.FD*((self.fr[:,None]==r)&(self.fr[None,:]==c))
                self.K.append((base+base.T)*len(O)/2)
                A=point_poly(t)
                a,b,h=A.shape
                z=np.zeros((n+1,n+1,n+1),dtype=np.int64)
                z[:a,:b,:h]=A
                if len(O)==2:z=z+z.transpose(1,0,2)
                self.Z.append(z[tuple(self.ks)])
        self.Z=np.array(self.Z).T
        self.Zf=self.Z/np.asarray(self.D,dtype=float)[:,None]
        self.K=np.array(self.K)
        for r,c in product(active,repeat=2):
            if r>c:continue
            self.F.append(([sum(a==r and b==c for a,b,t in o) for o in self.O],r,c))
            if r==c:
                self.F.append(([int(a==r and b==r and not any(t[j] for j in (1,2,3,5,6,7)))
                                for ((a,b,t),*_) in self.O],r,-1))
        for r in active:
            for a,b,h in product(range(r+1),range(8-r),range(n-6)):
                d=C(r,a)*C(7-r,b)*C(n-7,h)
                row=[sum(C(t[2],a-t[0])*C(t[5],b-t[3])*C(t[8],h-t[6])
                         for i,j,t in o if i==r) for o in self.O]
                if max(row):self.L.append((np.array(row,dtype=np.int64),r,d))
        self.Lf=np.array([row/d for row,r,d in self.L])
        self.lr=[r for row,r,d in self.L]

    def solve(self,profiles):
        # Search over the convex hull of all supplied *profiles*, not their
        # componentwise maximum. Thus a single Farkas certificate can exclude
        # hundreds of integer type-count vectors, without linearizing M_r*M_c.
        Ms=np.array(profiles,dtype=np.int64)
        n=self.n; N=len(self.O); m=len(Ms)
        mx=[max(1,int(max(Ms[:,r]*Ms[:,c]))) for ((r,c,t),*_) in self.O]
        mxv=np.array(mx)
        rows=[]; rhs=[]; scaled=[]; scales=[]
        def le(a,b,k=0):
            w=[int(x)*u for x,u in zip(a,mx)]+[int(x) for x in b]
            s=max(1,max(map(abs,w)),abs(k))
            rows.append(w);rhs.append(k);scales.append(s)
            scaled.append([x/s for x in w])
        le([0]*N,[1]*m,1);le([0]*N,[-1]*m,-1)
        for row,r,c in self.F:
            w=Ms[:,r] if c==-1 else Ms[:,r]*Ms[:,c]
            le(row,-w);le([-x for x in row],w)
        A,B,H=self.ks
        one=np.array([[sum(int(v)*C(n-7,a-b) for b,v in enumerate(M)) for M in Ms]
                      for a in range(n+1)],dtype=np.int64)
        probs=one/np.array([C(n,a) for a in range(n+1)])[:,None]
        upper=np.minimum(probs[A],probs[B]); lower=np.maximum(0,probs[A]+probs[B]-1)
        layerb=Ms[:,self.lr].T
        seen=set()
        for it in range(65):
            if monotonic()-start>267:return "time"
            mat=np.array(scaled)
            lp=linprog(np.r_[np.zeros(N+m),1.],
                       A_ub=np.column_stack((mat,-np.ones(len(rows)))),
                       b_ub=[z/s for z,s in zip(rhs,scales)],
                       bounds=[(0,1)]*(N+m)+[(0,None)],method="highs",
                       options={"time_limit":6.0})
            if not lp.success:return "solver"+str(lp.status)
            if lp.fun>1e-8:
                for prec in (10**10,10**15,10**19):
                    terms=[(i,max(0,round(-float(y)*prec))) for i,y in enumerate(lp.ineqlin.marginals) if y<0]
                    terms=[(i,k) for i,k in terms if k]
                    D=lcm(*(scales[i] for i,k in terms))
                    a=[0]*(N+m);z=0
                    for i,k in terms:
                        u=k*(D//scales[i]);z+=rhs[i]*u
                        a=[v+u*f for v,f in zip(a,rows[i])]
                    if sum(min(0,v) for v in a)>z:return ("EXACT",it,len(terms))
                return "uncertified"
            x=lp.x[:N]*mxv; lam=lp.x[N:N+m]
            q=self.Zf@x
            vv=[self.Lf@x-layerb@lam,q-upper@lam,lower@lam-q]
            new=0
            for typ,V in enumerate(vv):
                for j0 in np.argsort(V)[-12:][::-1]:
                    j=int(j0)
                    if V[j]<=1e-7:break
                    if (typ,j) in seen:continue
                    if typ==0:
                        row,r,d=self.L[j];le(row,-d*Ms[:,r])
                    else:
                        a,b=int(A[j]),int(B[j]); D=self.D[j]
                        # Python integers: near n=33, a denominator times a
                        # pattern count need not fit in int64.
                        wa=[int(w)*(D//C(n,a)) for w in one[a]]
                        wb=[int(w)*(D//C(n,b)) for w in one[b]]
                        if typ==1:le(self.Z[j],[-min(s,t) for s,t in zip(wa,wb)])
                        else:le(-self.Z[j],[max(0,s+t-D) for s,t in zip(wa,wb)])
                    seen.add((typ,j));new+=1
            ev,V=np.linalg.eigh(np.einsum("i,ijk->jk",x,self.K))
            for v in V[:,ev < -2e-6].T:
                u=v/np.sqrt(self.mar/self.FD)
                u=np.rint(u*1000/max(abs(u))).astype(np.int64)
                mu=np.array([sum(int(i)*int(w) for i,w in zip(u[self.fr==r],self.mar[self.fr==r]))
                             for r in range(4)],dtype=np.int64)
                means=[int(y)**2 for y in Ms@mu]
                row=[-self.FD*len(o)*int(u@J@u) for o,J in zip(self.O,self.J)]
                # E_F[(sum_members u(type(member,F)))^2] >= E_F[...]^2
                if np.dot(np.array(row,dtype=float),x)+np.dot(np.array(means,dtype=float),lam)>1e-5:
                    le(row,means);new+=1
            if not new:return "passes"
        return "cap"

remaining=set(R)
for n in (25,27,29,31,33,24,26,28,30,32):
    if monotonic()-start>258:break
    for active in ((2,3),(1,2,3),(0,2,3),(0,1,2,3),(1,3),(0,1,3)):
        P=sorted({M for k,M in remaining if k<=n and tuple(i for i,v in enumerate(M) if v)==active})
        if not P:continue
        model=Model(n,active)
        groups=[P]
        while groups and monotonic()-start<258:
            L=groups.pop(0)
            res=model.solve(L)
            print("at padded n",n,active,"profiles",len(L),res,flush=True)
            if isinstance(res,tuple):
                rem=set(L)
                remaining={(k,M) for k,M in remaining if k>n or M not in rem}
            elif res=="passes" and len(L)>=25 and L==P:
                groups.extend([L[:len(L)//2],L[len(L)//2:]])
        if monotonic()-start>258:break
    print("still open",len(remaining),sorted(Counter(k for k,M in remaining).items()),flush=True)
print("remaining:",len(remaining),"pairs;",len({M for k,M in remaining}),"profiles")
```
