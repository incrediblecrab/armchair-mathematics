```python
from itertools import product, permutations, combinations
from fractions import Fraction as F
from collections import Counter
from math import gcd, comb, prod
from time import monotonic
import numpy as np
from scipy.optimize import linprog, minimize

def dot(a,b): return sum(x*y for x,y in zip(a,b))
def prim(a):
    g=gcd(*a)
    if not g: return None
    if next(x for x in a if x)<0: g=-g
    return tuple(x//g for x in a)

def masks(k,R):
    planes={prim(a) for a in product(*(range(-i,i+1) for i in k)) if min(a)<0<max(a)}
    planes.update([(1,0,0),(0,1,0),(0,0,1)])
    inc={a:set() for a in planes}
    for (x,y,z),(u,v,w) in combinations(planes,2):
        p=prim((y*w-z*v,z*u-x*w,x*v-y*u))
        if p and min(p)>=0:
            inc[x,y,z].add(p);inc[u,v,w].add(p)
    eq=[[1<<R.index(tuple(r[i] for i in p)) for r in R]
        for p in permutations(range(3)) if tuple(k[i] for i in p)==k]
    active=sum(1<<R.index(tuple(int(i==j) for i in range(3))) for j in range(3))
    orders=set()
    M=3*max(k)**2+1
    for a,ps in inc.items():
        vs=list(ps)
        if len(vs)<2: continue
        j=next(j for j in range(3) if vs[0][j]*sum(vs[1])!=vs[1][j]*sum(vs[0]))
        vs.sort(key=lambda t:F(t[j],sum(t)))
        for p,q in zip(vs,vs[1:]):
            for h in [-1,1]:
                d=tuple(M*(p[i]+q[i])+h*a[i] for i in range(3))
                if min(d)>0:
                    costs=[dot(r,d) for r in R]
                    assert len(set(costs))==len(R)
                    orders.add(tuple(sorted(range(len(R)),key=costs.__getitem__)))
    V=set()
    for o in orders:
        m=0
        for i in o:
            m|=1<<i
            if m&active==active: V.add(m)
    return Counter(min(sum(b for i,b in enumerate(t) if m>>i&1) for t in eq) for m in V)

def K(n,r,h):
    return sum((-1)**i*comb(h,i)*comb(n-h,r-i)
               for i in range(max(0,r+h-n),min(h,r)+1))

def screen(k):
    R=list(product(*(range(a+1) for a in k)))
    M=np.array([prod(comb(a,i) for a,i in zip(k,h)) for h in R])
    L=np.array([[a-2*i for a,i in zip(k,h)] for h in R])
    W=np.array([[prod(K(a,j,i) for a,j,i in zip(k,r,h)) for h in R] for r in R])
    reps=masks(k,R)
    n=sum(k); B=2**(n-1)
    dirs=sorted((d for d in product(range(4),repeat=3) if gcd(*d)==1),
                key=lambda d:(max(d),sum(d),d))
    cnt=Counter()
    def test(mask):
        S=[r for i,r in enumerate(R) if mask>>i&1]
        A=[r for r in S if not any(r!=s and all(x<=y for x,y in zip(r,s)) for s in S)]
        W0=W[[i for i in range(len(R)) if not mask>>i&1]]
        G=tuple(2**(n-max(sum(r) for r in S if r[j])) for j in range(3))
        hi=tuple(int(x)//(2*g) for x,g in zip(M@np.abs(L),G))
        if any(x<y for x,y in zip(hi,k)): return None
        qs=set()
        def add(r,D):
            if min(r)<=0: return
            x,y,z=r
            q=(D*y*z*G[0]**2,D*x*z*G[1]**2,D*x*y*G[2]**2,B**2*x*y*z)
            g=gcd(*q)
            qs.add(tuple(i//g for i in q))
        for r in A: add(r,1)
        for r,s in combinations(A,2):
            for i in range(1,8): add(tuple(i*x+(8-i)*y for x,y in zip(r,s)),8)
        for r,s,t in combinations(A,3): add(tuple(x+y+z for x,y,z in zip(r,s,t)),3)
        qa=np.array(sorted(qs),dtype=np.int64).reshape(-1,4)
        assert all(sum(q[j]*hi[j]**2 for j in range(3))<2**63 for q in qs)
        def safe(v):
            x,y,z=v
            return np.any(qa[:,0]*x**2+qa[:,1]*y**2+qa[:,2]*z**2<=qa[:,3])
        def adaptive_cs(v):
            b=np.array([g*i/B for g,i in zip(G,v)])
            a=np.array(A,dtype=float); t=len(A)
            def fun(p):
                q=np.maximum(p@a,1e-14)
                return sum(b*b/q),-(a@(b*b/q**2))
            p=minimize(fun,np.ones(t)/t,jac=True,method="SLSQP",
                       bounds=[(0,1)]*t,constraints=[dict(type="eq",fun=lambda p:p.sum()-1,
                       jac=lambda p:np.ones(t))],options=dict(ftol=1e-13,maxiter=100)).x
            for D in [16,64,256,2**14,2**20]:
                w=[max(0,int(round(D*x))) for x in p]
                r=[sum(wi*a[j] for wi,a in zip(w,A)) for j in range(3)]
                if min(r)>0 and sum(F((g*i)**2*sum(w),q) for g,i,q in zip(G,v,r))<=B**2:
                    return True
            return False
        def support(d):
            c=L@d
            N=2**20
            if len(W0):
                res=linprog(-c,A_eq=W0,b_eq=np.zeros(len(W0)),bounds=list(zip(0*M,M)),
                            method="highs")
                assert res.success
                lam=[int(round(x*N)) for x in -res.eqlin.marginals]
                U=sum(int(m)*max(0,N*int(z)-sum(int(w)*v for w,v in zip(row,lam)))
                      for m,z,row in zip(M,c,W0.T))//N
            else: U=sum(int(m)*max(0,int(z)) for m,z in zip(M,c))
            return tuple(i*j for i,j in zip(d,G)),U
        # Exact projection nonmembership, using ALL signed forbidden rows,
        # not only the odd rows. N_h = number of positive outputs, 0<=N_h<=M_h.
        # T*N = y. For any integer v we need v.y <= max_{box} v.T.N.
        T=np.vstack((L.T,W0))
        def disjoint(v,fixed):
            y=[g*i for g,i in zip(G,v)]+[0]*len(W0)
            free=[i for i in range(len(R)) if i not in fixed]
            target=np.array(y)-sum((b*T[:,i] for i,b in fixed.items()),start=np.zeros(len(y),dtype=int))
            a=T[:,free]
            pp=linprog(np.r_[-target,M[free]],A_ub=np.c_[a.T,-np.eye(len(free))],
                       b_ub=np.zeros(len(free)),
                       bounds=[(-1,1)]*len(y)+[(0,None)]*len(free),method="highs")
            assert pp.success
            for N in [16,1024,2**20]:
                z=[int(round(N*i)) for i in pp.x[:len(y)]]
                if dot(z,list(map(int,target)))>sum(int(M[i])*max(0,dot(z,list(map(int,T[:,i]))))
                                                    for i in free):
                    return True
            return False
        memo={};cuts=[]
        stack=[(k,hi)]
        while stack:
            lo,hi=stack.pop()
            if safe(hi): continue
            hi=list(hi)
            def clip(co,U):
                rem=U-dot(co,lo)
                if rem<0: return False
                for j,t in enumerate(co):
                    if t: hi[j]=min(hi[j],lo[j]+rem//t)
                return True
            if not all(clip(co,U) for co,U in cuts) or safe(hi): continue
            if tuple(hi)==lo:
                for d in dirs:
                    if d not in memo: memo[d]=support(d)
                    co,U=memo[d]
                    if dot(co,lo)>U:
                        cuts.append((co,U));break
                else:
                    if adaptive_cs(lo): cnt["adaptive CS"]+=1;continue
                    if disjoint(lo,{}): cnt["signed cut"]+=1;continue
                    if all(disjoint(lo,{0:e,len(R)-1:f}) for e,f in product(range(2),repeat=2)):
                        cnt["corner split"]+=1;continue
                    return lo
                continue
            j=max(range(3),key=lambda j:(hi[j]-lo[j])*G[j])
            mid=(hi[j]+lo[j])//2
            hi0=hi[:];hi0[j]=mid
            lo1=list(lo);lo1[j]=mid+1
            stack.extend([(lo,tuple(hi0)),(tuple(lo1),tuple(hi))])
        return None
    bad=[]
    for m in sorted(reps):
        v=test(m)
        if v is not None: bad.append((hex(m),v))
    return len(reps),sum(reps.values()),bad,cnt

start=monotonic()
for n in range(3,9):
    for k in sorted([k for k in product(range(1,n),repeat=3)
                     if sum(k)==n and k[0]>=k[1]>=k[2]],reverse=True):
        reps,total,bad,cnt=screen(k)
        print(k,"representatives",reps,"active",total,"unresolved",len(bad),bad[:8],
              "extra certificates",dict(cnt),"elapsed",round(monotonic()-start,1),flush=True)
        if monotonic()-start>265: break
    if monotonic()-start>265: break
```
