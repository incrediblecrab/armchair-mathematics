```python
from math import comb, log, exp
from functools import lru_cache
import numpy as np
import sympy as sp

# Rank truncations of direct sums of two projective geometries over
# possibly different fields. q=1 denotes a Boolean factor.
@lru_cache(None)
def flats(n,k,q):
    if k==0 or k==n: return 1
    return flats(n-1,k-1,q)+q**k*flats(n-1,k,q)

@lru_cache(None)
def whit(n,q):
    w=[1]
    for j in range(n):
        c=q**j
        w=[a+c*b for a,b in zip(w+[0],[0]+w)]
    return w

def study(q,p,A,B):
    @lru_cache(None)
    def mob(a,b,t):
        if t==a+b: return q**comb(a,2)*p**comb(b,2)
        # Truncation to rank t: cancellation of the first t signed
        # Whitney numbers determines the new top Mobius number.
        u,v=whit(a,q),whit(b,p)
        return sum((-1)**(t-1-i-j)*u[i]*v[j]
                   for i in range(min(a,t-1)+1)
                   for j in range(min(b,t-1-i)+1))
    @lru_cache(None)
    def H(a,b,t):
        if t==0: return (1,)
        # Difference array for adding scalar multiples of x+...+x^(d-1).
        diff=[0]*(t+1)
        for i in range(min(a,t-2)+1):
            for j in range(min(b,t-i-2)+1):
                d=t-i-j
                c=flats(a,i,q)*flats(b,j,p)*mob(a-i,b-j,d)
                for k,v in enumerate(H(i,j,i+j)):
                    diff[k+1]+=c*v
                    diff[k+d]-=c*v
        h=[]; acc=0
        for z in diff[:-1]:
            acc+=z; h.append(acc)
        h[0]+=mob(a,b,t)
        assert h==h[::-1]
        return tuple(h)
    for a,b in [(A,B),(A//2,B),(A,B//2)]:
        for t in range(5,a+b+1):
            yield (q,p,a,b,t),H(a,b,t)

def gam(h):
    d=len(h)-1
    g=[]
    for j in range(d//2+1):
        g.append(h[j]-sum(v*comb(d-2*i,j-i) for i,v in enumerate(g)))
    return g

def exact_separation(g):
    # Floating roots suggest rational separators; only exact integer
    # sign checks are used to certify that all roots are real.
    k=len(g)-1
    scale=(log(g[0])-log(g[-1]))/k
    coeff=[exp(log(c)-log(g[0])+i*scale) for i,c in enumerate(g)]
    roots=np.roots(coeff[::-1])
    v=sorted(-float(z.real)*exp(scale) for z in roots)
    if min(v)>0:
        signs=True
        for j,(a,b) in enumerate(zip(v,v[1:]),1):
            m,n=((a*b)**0.5).as_integer_ratio()
            val=sum(c*(-m)**i*n**(k-i) for i,c in enumerate(g))
            if (-1)**j*val<=0:
                signs=False; break
        if signs:
            return min((b-a)/(a+b) for a,b in zip(v,v[1:]))
    X=sp.Symbol("X")
    poly=sp.Poly.from_list(g[::-1],X)
    intervals=poly.intervals()
    if sum(m for _,m in intervals)!=k: return -1
    return 0

n=0; best=(2,None)
for q,p in [(1,1),(2,1),(7,1),(127,1),(8191,1),(2,2),(3,2),
            (7,2),(31,2),(8191,2),(7,7),(127,7),(127,127),(8191,127)]:
    for label,h in study(q,p,12,10):
        g=gam(h); score=exact_separation(g); n+=1
        if score<0:
            print("COUNTEREXAMPLE:",label,"H =",h,"gamma =",g,flush=True)
            raise SystemExit
        if score<best[0]: best=score,label
print("Exact all-real certificates:",n,"; closest sampled roots:",best)
```
