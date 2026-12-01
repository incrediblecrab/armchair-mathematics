```python
# Theorem 4.9 gives a useful way to rule out a whole search space.
# If N=trunc(M), splitting the flag h-number according to the final rank gives
# H*_M = sum_{hyperplanes B} F*_{M|B} - F*_N.
# For a rank-r paving M, the minors on the right are all uniform. In the
# common interlacing basis of Prop. 6.10 the coefficient of basis vector k is
# sum_B C(|B|-1-k,r-2-k) - C(n-1-k,r-2-k). It is nonnegative: fix a
# (k+1)-subset A and count the (r-1)-subsets containing A by their unique
# hyperplane. The hyperplanes containing A already give the subtracted term.
# Thus look OUTSIDE paving. Here we screen duals of paving matroids, allowing
# small circuits and testing the interactions of several sizes of circuit.
import math, itertools, random
import numpy as np
from functools import lru_cache
from math import comb

def gamma(h):
    d=len(h)-1; g=[]
    for j in range(d//2+1):
        g.append(h[j]-sum(g[k]*comb(d-2*k,j-k) for k in range(j)))
    return tuple(g)

@lru_cache(None)
def single(r,n,c):
    # Flat orbits of trunc_r(U_{c-1,c} + Boolean(n-c)).
    # c=0 denotes U_{r,n}. A single designated circuit is the only change
    # to the uniform independence test on sets of size at most r.
    cap=max(0,c-1)
    pts=[(i,j,(i if i<c else cap)+j)
         for i in range(c+1) if c==0 or i!=c-1
         for j in range(min(n-c,r-1)+1) if (i if i<c else cap)+j<r]
    pts.sort(key=lambda t:t[2]); pts.append((c,n-c,r))
    aug=[]
    for idx,(i,j,t) in enumerate(pts):
        if not t:
            aug.append([1]); continue
        byrank=[[0]*(k+1) for k in range(t)]
        for (u,v,k),p in zip(pts[:idx],aug):
            if k<t and u<=i and v<=j:
                w=comb(i,u)*comb(j,v)
                for a,z in enumerate(p):byrank[k][a]+=w*z
        f=[0]*(t+1)
        for k,b in enumerate(byrank):
            d=t-k; s=(-1)**(1+d)
            for a,z in enumerate(b):
                for l in range(a,a+d+1):f[l]+=s*z
        aug.append(f)
    h=aug[-1].copy()
    for k,b in enumerate(byrank):
        d=r-k
        for a,z in enumerate(b):h[a+d]+=(-1)**d*z
    assert h[-1]==0 and h[:-1]==h[-2::-1]
    return gamma(h[:-1])

def gap(g):
    if min(g)<=0:return -2.
    s=(math.log(g[0])-math.log(g[-1]))/(len(g)-1)
    z=np.roots([math.exp(math.log(a)-math.log(g[0])+i*s)
                for i,a in reversed(list(enumerate(g)))])
    if max(abs(z.imag)/abs(z))>1.e-6:return -float(max(abs(z.imag)/abs(z)))
    a=sorted(-z.real)
    return min(a[j+1]/a[j]-1 for j in range(len(a)-1))

# Construct circuits on [n] with pairwise unions of size >= r+2. Complements
# are compatible hyperplane blocks of a paving matroid of rank n-r; complete
# by taking every uncovered (n-r-1)-subset as a hyperplane of that size.
# Along a permutation, all rank changes from uniform up to prefix size r+1
# can involve only one designated circuit. Hence the rank-sequence invariant,
# and every linear function of the flag vector, change additively. Below
# we also cross-check the polynomial directly on several actual examples.
def direct(r,n,C):
    def rk(s):
        return r if s.bit_count()>r else s.bit_count()-int(any(s&c==c for c in C))
    flats=[]
    for s in range(1<<n):
        t=rk(s)
        if all(rk(s|1<<j)>t for j in range(n) if not s>>j&1):
            flats.append((t,s))
    flats.sort(); aug=[]
    for i,(t,s) in enumerate(flats):
        if not t:aug.append([1]);continue
        f=[0]*(t+1); h=[0]*(t+1)
        for (k,v),p in zip(flats[:i],aug):
            if v&s!=v:continue
            d=t-k
            for a,x in enumerate(p):
                for l in range(d+1):f[l+a]-=(-1)**d*x
                h[d+a]+=(-1)**d*x
        aug.append(f)
    return gamma([x+y for x,y in zip(f,h)][:-1])

rng=random.Random(277629)
best=None; total=0; validated=0
for r,n in [(5,9),(6,11),(7,12),(8,15),(9,18),(11,19),(13,22),
            (15,23),(17,26),(20,30),(25,32)]:
    base=single(r,n,0)
    delta={c:tuple(a-b for a,b in zip(single(r,n,c),base)) for c in range(2,r+1)}
    for rep in range(45):
        C=[]; g=list(base)
        lo=rng.randrange(2,r+1)
        for trial in range(550):
            c=rng.randint(lo,r)
            s=sum(1<<a for a in rng.sample(range(n),c))
            if all((t|s).bit_count()>=r+2 for t in C):
                C.append(s)
                g=[a+b for a,b in zip(g,delta[c])]
        if r==5 and rep<4:
            assert direct(r,n,C)==tuple(g); validated+=1
        score=gap(g); total+=1
        if best is None or score<best[0]:best=(score,r,n,C,g)
        if score<0:break
    if best[0]<0:break
print("Direct lattice cross-checks:",validated,"; dual-paving screens:",total)
print("Smallest relative gamma-root gap; rank, n:",best[:3])
if best[0]<0:print("Circuit masks and exact gamma coefficients:",best[3:])
```

