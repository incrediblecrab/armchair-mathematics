```python
from functools import lru_cache
from math import comb, log
from itertools import accumulate
from random import Random
import numpy as np
import sympy as sp

# Vary the fields along a tower of projective cones; q=1 means append a
# coloop. Include the augmented invariant: any bad augmented example over
# a finite field is also a target for an ordinary dual example, by one
# further very large cone (the hyperplane sections dominate its polynomial).
@lru_cache(None)
def flats(S):
    if not S:return {():1}
    q=S[-1]; out={}
    for T,n in flats(S[:-1]).items():
        out[T]=out.get(T,0)+n*q**len(T)
        U=T+(q,);out[U]=out.get(U,0)+n
    return out

@lru_cache(None)
def B(d):return tuple((-1)**i*comb(d-i,i) for i in range(d//2+1))

@lru_cache(None)
def term(T,d,aug):
    a=gp(T,len(T),True);b=B(d-(not aug));z=(-1)**(d-1)
    out=[0]*(len(a)+len(b)-1)
    for i,c in enumerate(a):
        for j,v in enumerate(b):out[i+j]+=c*v*z
    return tuple(out)

@lru_cache(None)
def gp(S,r,aug):
    if not r:return (1,)
    out=[0]*((r-(not aug))//2+1)
    for T,n in flats(S).items():
        if len(T)>=r:continue
        for i,v in enumerate(term(T,r-len(T),aug)):out[i]+=n*v
    return tuple(out)

# Exact and scale-independent screen. At consecutive positive rationals
# z_i test the signs of g(-z_i). With d sign changes all roots are certified.
# Use nearby floats only for suggesting what rationals to try.
def exact_alternates(g):
    d=len(g)-1
    if d<2:return True
    # square roots of g[i-1]/g[i+1], near geometric means of consecutive
    # tropical roots. Evaluate at dyadic approximations, without overflow.
    sign=lambda x:(x>0)-(x<0)
    for i in range(1,d):
        h=(g[i-1].bit_length()-g[i+1].bit_length())//2
        a=g[i-1]<<max(0,-2*h);b=g[i+1]<<max(0,2*h)
        n=round(256*(a/b)**0.5)
        p=n<<max(0,h);q=256<<max(0,-h)
        v=g[-1];den=1
        for c in g[-2::-1]:
            den*=q;v=c*den-p*v
        if sign(v)!=(-1)**i:return False
    # g_i^2/g_{i-1}g_{i+1}>1 makes the candidate points ordered;
    # explicitly check their order in the rare case of nearly equal ratios.
    return all(g[i]**2>g[i-1]*g[i+1]*2 for i in range(1,d))

def numeric_suggest(g):
    # When some roots have vastly different scales, sample separately
    # in each coefficient-ratio gap. This is only an extra search screen.
    d=len(g)-1
    lg=np.array([log(v) for v in g])
    piv=-np.diff(lg)
    if np.any(np.diff(piv)<=0):return False
    xs=np.unique(np.r_[piv[0]-5,piv[-1]+5,piv,
                       *(piv[:-1]+v*np.diff(piv) for v in (.12,.25,.375,.5,.625,.75,.88))])
    a=lg[None,:]+xs[:,None]*np.arange(d+1)
    v=(np.exp(a-np.max(a,axis=1)[:,None])@((-1.)**np.arange(d+1)))
    return np.count_nonzero(np.signbit(v[:-1])!=np.signbit(v[1:]))==d

rng=Random(1703);sus=0;cnt=0;seen=set()
for _ in range(4500):
    p=rng.choice([2,3,5,7])
    levels=[p**rng.choice([1,2,3])]
    for k in range(rng.randint(1,3)):
        u=levels[-1]**rng.choice([2,3,4,5])
        if u.bit_length()<150:levels.append(u)
    S=()
    for q in levels:
        S+=(q,)*rng.randint(1,4)
        S+=(1,)*rng.randint(0,2)
    if not 5<=len(S)<=16:continue
    for r in {len(S),rng.randint(5,len(S))}:
        for aug in (False,True):
            key=S,r,aug
            if key in seen:continue
            seen.add(key);cnt+=1
            g=gp(*key)
            if exact_alternates(g) or numeric_suggest(g):continue
            sus+=1
            f=sp.Poly.from_list(g[::-1],sp.Symbol('t'))
            # Check all roots negative and real by signs of exact Sturm
            # polynomials at -infinity and at zero, allowing multiplicities.
            for fac,mult in f.sqf_list()[1]:
                if fac.count_roots(-sp.oo,0)!=fac.degree():
                    print("FOUND",key,g,flush=True);raise SystemExit
    if flats.cache_info().currsize>9500:
        flats.cache_clear();term.cache_clear();gp.cache_clear()
print("checked",cnt,"sent to exact Sturm fallback",sus,flush=True)
```
