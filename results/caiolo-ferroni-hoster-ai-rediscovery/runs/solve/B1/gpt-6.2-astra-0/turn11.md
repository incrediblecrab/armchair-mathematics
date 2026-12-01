```python
from math import comb
from functools import lru_cache as memo
from fractions import Fraction
from itertools import combinations
import numpy as np
# Counts of permutations with a prescribed exact descent set for iterated cones.
# Remove the smallest label; its insertion position j=0,...,n-1 carries q**j.
def step(weights,q,n):
    res=[0]*(1<<(n-1))
    for mask,w in enumerate(weights):
        if not w: continue
        for j in range(n):
            lo=(1<<max(0,j-1))-1
            high=(mask>>j)<<(j+1)
            new=high|(mask&lo)|((1<<(j-1)) if j else 0)
            res[new]+=w*q**j
    return res
def test(g):
    if len(g)==3:return g[1]**2<4*g[0]*g[2]
    if len(g)==4:
        a,b,c,d=g
        return b*b*c*c-4*a*c**3-4*b**3*d+18*a*b*c*d-27*a*a*d*d<0
    z=np.roots([float(Fraction(v*g[0]**(i-1),g[1]**i)) if i else 1 for i,v in enumerate(g)][::-1])
    return max(abs(x.imag/x.real) for x in z)>1.e-6
def run():
    from random import Random
    rand=Random(127)
    for n in range(5,14):
        for it in range(320):
            exps=[rand.choice([0,1,1,2,4,8,16,32]) for _ in range(n-1)]
            if it%2==0:exps.sort()
            w=[1]
            for i,a in enumerate(exps):w=step(w,2**a,i+2)
            for r in range(5,n+1):
                g=[0]*((r-1)//2+1)
                for S in range(1<<(r-2)):
                    if S&(S<<1):continue
                    g[S.bit_count()]+=w[((1<<(r-1))-1)^S]
                if test(g):
                    print("candidate",n,r,exps,g,flush=True)
                    if exps==sorted(exps):return
                    break
        print("done",n,flush=True)
run()
```
