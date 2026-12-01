```python
# Enrich one flat of PG(r-1,q) to a full PG(k-1,Q), with F_q inside F_Q.
# This changes rank-two intervals by very different amounts on different flags.
from math import log,exp
from functools import lru_cache
import random,time,numpy as np
import sympy as sp

@lru_cache(None)
def gb(n,k,q):
    if k<0 or k>n:return 0
    if not k or k==n:return 1
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)

@lru_cache(None)
def trace(v,t,vv,tt,q,Q):
    # Number of vv-spaces in F_Q^v with a *specified* rational trace of
    # dimension tt in a distinguished F_q^t, by subspace Moebius inversion.
    return sum((-1)**j*q**(j*(j-1)//2)*gb(t-tt,j,q)*gb(v-tt-j,vv-tt-j,Q)
               for j in range(min(vv-tt,t-tt)+1))

def enriched(r,k,q,Q):
    # A flat is a pair (U,V) of a q-flat in the outer geometry and a
    # Q-flat in the enriched k-space, with identical q-rational trace T.
    # Record dimensions u,v,t.  The flat rank is u+v-t.
    def lower(s):
        u,v,t=s
        for tt in range(t+1):
            c=gb(t,tt,q)
            for vv in range(tt,v+1):
                a=trace(v,t,vv,tt,q,Q)
                if not a:continue
                for j in range(u-t+1):
                    yield (j+tt,vv,tt),a*c*gb(u-t,j,q)*q**((t-tt)*j)
    top=(r,k,k)
    tags=sorted((s for s,_ in lower(top)),key=lambda s:s[0]+s[1]-s[2])
    ix={s:i for i,s in enumerate(tags)}
    return [u+v-t for u,v,t in tags],[{ix[t]:v for t,v in lower(s)} for s in tags]

def gam(M):
    R,Z=M;n=R[-1]
    E=sum(v for t,v in Z[-1].items() if R[t]==1)
    bits=E.bit_length()*n+2; base=1<<bits
    Q=[1,1]
    for _ in range(2,n+1):Q.append(Q[-1]-base*Q[-2])
    F=[]; W=[0]*n
    for t,(k,row) in enumerate(zip(R,Z)):
        if k==n:break
        z=sum((1 if (k-R[s])%2 else -1)*Q[k-R[s]]*v*F[s] for s,v in row.items() if s!=t) if k else 1
        F.append(z); W[k]+=Z[-1][t]*z
    for r in range(5,n+1):
        z=sum((1 if (r-k)%2 else -1)*Q[r-k-1]*W[k] for k in range(r))
        g=[]
        for _ in range((r-1)//2+1):
            g.append(z&(base-1)); z>>=bits
        assert z==0 and min(g)>0
        yield r,g

def check(g):
    d=len(g)-1; scale=(log(g[0])-log(g[-1]))/d
    b=[log(c)-log(g[0])+i*scale for i,c in enumerate(g)]
    roots=sorted(abs(z)*exp(scale) for z in np.roots([exp(v-max(b)) for v in b[::-1]]))
    for j in range(d-1):
        v,w=float((roots[j]*roots[j+1])**.5).as_integer_ratio()
        z=g[-1]; h=1
        for c in g[-2::-1]:
            h*=w; z=-v*z+c*h
        if z*(-1)**(j+1)<=0:break
    else:return True,min((v-u)/v for u,v in zip(roots,roots[1:]))
    # Exact Sturm count via a Hermite matrix: all roots real iff PSD.
    # Use integer Newton sums for monic polynomial of roots g[-1]*t.
    a=[1]+[g[d-i]*g[d]**(i-1) for i in range(1,d+1)]
    s=[d]
    for i in range(1,2*d-1):
        s.append(-sum(a[j]*s[i-j] for j in range(1,min(d,i-1)+1))-(i*a[i] if i<=d else 0))
    H=sp.Matrix(d,d,lambda i,j:s[i+j])
    for m in range(1,d+1):
        det=H[:m,:m].det(method="bareiss")
        if det<0:return False,0
        if det==0:
            p=sp.Poly.from_list(g[::-1],sp.Symbol("t"))
            return p.sqf_part().count_roots(-sp.oo,sp.oo)==p.sqf_part().degree(),0
    return True,0

assert list(gam(enriched(7,4,3,3)))==list(gam(enriched(7,2,3,3)))
rng=random.Random(920103)
start=time.monotonic(); done=cnt=0; best=(2,None)
while done<2000 and time.monotonic()-start<115:
    n=rng.randrange(6,19); k=rng.randrange(2,n)
    q=rng.choice([2,3,4,7,16,101]); Q=q**rng.choice([2,3,4,6,9,15])
    for r,g in gam(enriched(n,k,q,Q)):
        ok,sep=check(g)
        if not ok:
            print("COUNTEREXAMPLE:",n,k,q,Q,r,g,flush=True)
            raise SystemExit
        if sep<best[0]:best=(sep,(n,k,q,Q,r))
        cnt+=1
    done+=1
print(done,"flat enrichments;",cnt,"truncation polynomials certified;",best)
```

