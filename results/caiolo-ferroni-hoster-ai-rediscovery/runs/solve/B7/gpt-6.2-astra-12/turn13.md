```python
# Use a generic vector configuration with many independently chosen
# columns in each of several overlapping prescribed subspaces. Saturated
# blocks need not be nested, disjoint, or modular.
from math import comb,log,exp
from functools import lru_cache
import random,time,numpy as np,sympy as sp

def blockgam(f,N):
    n=len(N); full=(1<<n)-1; r=f[full]
    @lru_cache(None)
    def light(C,D):
        # A flat in the restriction to blocks C has all columns of blocks
        # D and j further columns, which are coloops of that restriction.
        # Rank(S) = min_A f(A) + |S outside A|.
        rem=C^D; ids=[i for i in range(n) if rem>>i&1]
        a=[0]*(f[C]-f[D]+1)
        if not ids:return [1]
        limits=[(mask,f[D|mask]-f[D]-1) for mask in range(1,1<<n) if mask&~rem==0]
        if min(v for _,v in limits)<0:return a
        def rec(t,tot,w,L):
            if t==len(ids):
                a[tot]+=w
                return
            i=ids[t]; bit=1<<i
            cap=min(v for m,v in L if m&bit)
            for k in range(min(cap,N[i]-1)+1):
                rec(t+1,tot+k,w*comb(N[i],k),[(m^bit if m&bit else m,v-k if m&bit else v) for m,v in L if m!=bit])
        rec(0,0,1,limits)
        return a
    bits=r*sum(N).bit_length()+2; B=1<<bits
    Q=[1,1]
    for j in range(2,r+1):Q.append(Q[-1]-B*Q[-2])
    sQ=[(1 if i%2 else -1)*z for i,z in enumerate(Q)]
    F={}; W=[]
    for C in range(full+1):
        cap=r-f[C]
        if C and f[C]==f[C^(C&-C)]==0:continue
        L={}
        for D in range(C+1):
            if D&~C:continue
            for j,c in enumerate(light(C,D)):
                if c:L[D,j]=c
        for k in range(cap+1):
            d=f[C]+k; w=[0]*d
            for (D,j),c in L.items():
                for h in range(k+1):
                    l=f[D]+j+h
                    if l<d:w[l]+=c*comb(k,h)*F[D,j+h]
            F[C,k]=sum(sQ[d-l]*v for l,v in enumerate(w)) if d else 1
            if C==full:W=w
    light.cache_clear()
    for d in range(5,r+1):
        z=sum((1 if (d-i)%2 else -1)*Q[d-i-1]*v for i,v in enumerate(W[:d]))
        g=[]
        for _ in range((d-1)//2+1):
            g.append(z&(B-1)); z>>=bits
        assert z==0 and min(g)>0
        yield d,g

def certify(g):
    d=len(g)-1; scale=(log(g[0])-log(g[-1]))/d
    a=[log(c)+i*scale for i,c in enumerate(g)]
    roots=sorted(abs(z)*exp(scale) for z in np.roots([exp(v-max(a)) for v in a[::-1]]))
    for j in range(d-1):
        v,w=float((roots[j]*roots[j+1])**.5).as_integer_ratio()
        z=g[-1]; h=1
        for c in g[-2::-1]:
            h*=w; z=-v*z+c*h
        if z*(-1)**(j+1)<=0:break
    else:return True,min((v-u)/v for u,v in zip(roots,roots[1:]))
    p=sp.Poly.from_list(g[::-1],sp.Symbol("t"))
    return sum(m for _,m in p.intervals())==d,0

assert list(blockgam([0,5,5,5],[6,9]))==list(blockgam([0,5],[15]))
rng=random.Random(9206);start=time.monotonic();done=cnt=0;best=(2,None)
while done<4000 and time.monotonic()-start<140:
    b=rng.choice([3,3,4,4,5]); n=rng.randrange(5,16)
    masks=[rng.randrange(1,1<<b) for j in range(n)]
    f=[sum(bool(t&s) for t in masks) for s in range(1<<b)]
    if min(f[1<<i] for i in range(b))==0:continue
    # Optionally take a generic projection of the collection of subspaces.
    cap=rng.randint(5,n)
    f=[min(v,cap) for v in f]
    N=[f[1<<i]+rng.choice([1,2,7,10**2,10**4,10**9]) for i in range(b)]
    for r,g in blockgam(f,N):
        ok,sep=certify(g)
        if not ok:
            print("COUNTEREXAMPLE:",r,"row incidence masks",masks,"projection",cap,"counts",N,"gamma",g,flush=True)
            raise SystemExit
        if sep<best[0]:best=(sep,(masks,cap,N,r))
        cnt+=1
    done+=1
print(done,"overlapping subspace configurations;",cnt,"polynomials certified;",best)
```
