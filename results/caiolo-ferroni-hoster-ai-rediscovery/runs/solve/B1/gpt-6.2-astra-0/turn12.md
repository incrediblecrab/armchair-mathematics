```python
from math import comb
from fractions import Fraction
from random import Random
import numpy as np
from functools import lru_cache

def step(w,q,k):
    z=[0]*(1<<(k-1))
    for j in range(k):
        lo=(1<<max(0,j-1))-1
        e=(1<<(j-1)) if j else 0
        v=q**j
        for m,a in enumerate(w):
            z[((m>>j)<<(j+1))|(m&lo)|e]+=v*a
    return z
def test(g):
    if len(g)==3:return g[1]**2<4*g[0]*g[2]
    if len(g)==4:
        a,b,c,d=g
        return b*b*c*c-4*a*c**3-4*b**3*d+18*a*b*c*d-27*a*a*d*d<0
    z=np.roots([float(Fraction(v*g[0]**(i-1),g[1]**i)) if i else 1 for i,v in enumerate(g)][::-1])
    return max(abs(x.imag/x.real) for x in z)>1.e-6
def run():
    rand=Random(625)
    for it in range(4000):
        n=rand.randint(5,12)
        exps=sorted(rand.choices([1,2,4,8,16,32,64],k=n-1))
        for i in range(n-1):
            if rand.random()<0.45:exps[i]=0
        w=[1]
        for k,a in enumerate(exps):w=step(w,2**a,k+2)
        for r in range(5,n+1):
            g=[0]*((r-1)//2+1)
            for s in range(1<<(r-2)):
                if not(s&(s<<1)):g[s.bit_count()]+=w[((1<<(r-1))-1)^s]
            if test(g):
                print("candidate",r,exps,g,flush=True);return
    print("none")
run()
```
