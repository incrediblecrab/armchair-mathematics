```python
from itertools import product, combinations, permutations
from fractions import Fraction
from collections import Counter
from math import gcd, comb, prod
from time import monotonic
import numpy as np
from scipy.optimize import linprog

def dot(a,b): return sum(x*y for x,y in zip(a,b))
def prim(a):
    g=gcd(*a)
    if not g: return None
    return tuple(i//(g if next(i for i in a if i)>0 else -g) for i in a)
def prefixes(k,R):
    planes={prim(a) for a in product(*(range(-i,i+1) for i in k)) if min(a)<0<max(a)}
    planes.update([(1,0,0),(0,1,0),(0,0,1)])
    inc={a:set() for a in planes}
    for (x,y,z),(u,v,w) in combinations(planes,2):
        p=prim((y*w-z*v,z*u-x*w,x*v-y*u))
        if p and min(p)>=0:
            inc[x,y,z].add(p);inc[u,v,w].add(p)
    eqmaps=[[1<<R.index(tuple(r[i] for i in p)) for r in R]
            for p in permutations(range(3)) if tuple(k[i] for i in p)==k]
    active=sum(1<<R.index(tuple(int(i==j) for i in range(3))) for j in range(3))
    masks=set()
    M=3*max(k)**2+1
    for a,ps in inc.items():
        vs=list(ps)
        if len(vs)<2: continue
        j=next(j for j in range(3) if vs[0][j]*sum(vs[1])!=vs[1][j]*sum(vs[0]))
        vs.sort(key=lambda t:Fraction(t[j],sum(t)))
        for p,q in zip(vs,vs[1:]):
            for h in [-1,1]:
                d=tuple(M*(p[i]+q[i])+h*a[i] for i in range(3))
                if min(d)<=0: continue
                m=0
                for i in sorted(range(len(R)),key=lambda i:dot(R[i],d)):
                    m|=1<<i
                    if m&active==active: masks.add(m)
    return Counter(min(sum(b for i,b in enumerate(t) if m>>i&1) for t in eqmaps) for m in masks)

def K(n,r,h):
    return sum((-1)**i*comb(h,i)*comb(n-h,r-i)
               for i in range(max(0,r+h-n),min(h,r)+1))

# Independent verifier: all subdivisions are boxes in integer singleton-grid
# coordinates. It uses no hull construction or clipping incidence information.
def setup(k):
    R=list(product(*(range(a+1) for a in k)))
    H=[h for h in R if h<tuple(a-i for a,i in zip(k,h))]
    M=np.array([prod(comb(a,i) for a,i in zip(k,h)) for h in H])
    L=np.array([[a-2*i for a,i in zip(k,h)] for h in H])
    W=np.array([[prod(K(a,j,i) for a,j,i in zip(k,r,h)) for h in H] for r in R])
    n=sum(k); B=2**(n-1)
    dirs=[d for d in product(range(4),repeat=3) if gcd(*d)==1 and sum(i>0 for i in d)>=2]
    dirs.sort(key=lambda d:(max(d),sum(d),d))
    def test(mask):
        S=[r for i,r in enumerate(R) if mask>>i&1]
        A=[r for r in S if not any(r!=s and all(i<=j for i,j in zip(r,s)) for s in S)]
        W0=W[[i for i,r in enumerate(R) if sum(r)%2 and not(mask>>i&1)]]
        G=tuple(2**(n-max(sum(r) for r in S if r[j])) for j in range(3))
        hi=tuple(int(x)//g for x,g in zip(M@np.abs(L),G))
        if any(x<y for x,y in zip(hi,k)): return True,0,0
        # CS certificate: if r/D is an average of allowed signatures,
        # sum (B*b_j)^2*D/r_j <= B^2 proves safety.
        qs=set()
        def add(r,D):
            if min(r)<=0: return
            x,y,z=r
            q=(D*y*z*G[0]**2,D*x*z*G[1]**2,D*x*y*G[2]**2,B**2*x*y*z)
            g=gcd(*q)
            qs.add(tuple(i//g for i in q))
        for r in A: add(r,1)
        for r,s in combinations(A,2):
            for i in range(1,8):
                add(tuple(i*x+(8-i)*y for x,y in zip(r,s)),8)
        for r,s,t in combinations(A,3):
            add(tuple(x+y+z for x,y,z in zip(r,s,t)),3)
        qa=np.array(sorted(qs),dtype=np.int64).reshape(-1,4)
        def safe(v):
            x,y,z=v
            return np.any(qa[:,0]*x**2+qa[:,1]*y**2+qa[:,2]*z**2<=qa[:,3])
        cuts=[]
        memo={}
        def support(d):
            c=L@d
            N=2**20
            if len(W0):
                res=linprog(-c,A_eq=W0,b_eq=np.zeros(len(W0)),bounds=list(zip(-M,M)),method="highs")
                assert res.success
                lam=[int(round(x*N)) for x in -res.eqlin.marginals]
                U=sum(int(m)*abs(N*int(z)-sum(int(w)*v for w,v in zip(row,lam)))
                      for m,z,row in zip(M,c,W0.T))//N
            else: U=sum(int(m)*abs(int(z)) for m,z in zip(M,c))
            co=tuple(i*j for i,j in zip(d,G))
            return co,U
        nodes=0
        stack=[(k,hi)]
        while stack:
            lo,hi=stack.pop()
            nodes+=1
            if safe(hi): continue
            hi=list(hi)
            def clip(co,U):
                rem=U-dot(co,lo)
                if rem<0: return False
                for j,t in enumerate(co):
                    if t: hi[j]=min(hi[j],lo[j]+rem//t)
                return True
            if not all(clip(co,U) for co,U in cuts): continue
            if safe(hi): continue
            if tuple(hi)==lo:
                for d in dirs:
                    if d not in memo: memo[d]=support(d)
                    co,U=memo[d]
                    if dot(co,lo)>U:
                        cuts.append((co,U));break
                else: return False,nodes,lo
                continue
            j=max(range(3),key=lambda j:(hi[j]-lo[j])*G[j])
            mid=(hi[j]+lo[j])//2
            hi0=hi[:];hi0[j]=mid
            lo1=list(lo);lo1[j]=mid+1
            stack.extend([(lo,tuple(hi0)),(tuple(lo1),tuple(hi))])
        return True,nodes,len(cuts)
    return R,prefixes(k,R),test

start=monotonic()
for n in range(3,9):
    for k in sorted([k for k in product(range(1,n),repeat=3)
                     if sum(k)==n and k[0]>=k[1]>=k[2]],reverse=True):
        R,mult,test=setup(k)
        fail=[];nodes=0;ct=0
        for m in sorted(mult):
            ok,j,x=test(m);nodes+=j;ct+=1
            if not ok: fail.append((hex(m),x))
            if monotonic()-start>273: break
        print(k,"active",sum(mult.values()),"tested",ct,"/",len(mult),"box nodes",nodes,
              "unresolved",len(fail),fail[:4],"elapsed",round(monotonic()-start,1),flush=True)
        if monotonic()-start>273: break
    if monotonic()-start>273: break
```
