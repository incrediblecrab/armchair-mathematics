```python
from math import comb
from functools import lru_cache
import random, numpy as np, sympy as sp, time
x=sp.symbols('x')
# Try a different mechanism: a q-geometry with one layer e_i+span{e_j:j<_P i}
# per element of a naturally labeled poset. For large q the reverse label orders
# of typical NBC bases should be precisely the linear extensions of P.
# Search their stable-descent enumerators first.
def gamma(P):
    n=len(P);full=(1<<n)-1;bits=max(32,n*n.bit_length())
    @lru_cache(None)
    def dp(S,last,down):
        if S==full:return 1
        z=0;avail=full^S
        while avail:
            u=avail&-avail;avail-=u;k=u.bit_length()-1
            if P[k]&~S:continue
            if k<last:
                if not down:z+=dp(S|u,k,True)<<bits
            else:z+=dp(S|u,k,False)
        return z
    # ban a descent at position 1
    v=sum(dp(1<<k,k,True) for k in range(n) if not P[k])
    mask=(1<<bits)-1;g=[]
    while v:g.append(v&mask);v>>=bits
    return tuple(g)

@lru_cache(None)
def bad(g):
    if len(g)<3:return False
    if len(g)==3:return g[1]**2<4*g[2]*g[0]
    rr=np.roots(g[::-1])
    if max(abs(z.imag) for z in rr)<1e-7:return False
    p=sp.Poly.from_list(g[::-1],x)
    return sum(m for _,m in p.intervals())!=p.degree()

rng=random.Random(92187);start=time.monotonic()
for z in range(16000):
    # Near-ordinal sums of small blocks; a sparse set of longer-range defects.
    b=rng.choice([2,3,4]);blocks=[rng.choice([b,b,b,rng.randrange(1,5)]) for _ in range(rng.randrange(2,7))]
    n=sum(blocks);lev=[i for i,v in enumerate(blocks) for _ in range(v)]
    P=[sum(1<<i for i in range(j) if lev[i]<lev[j]) for j in range(n)]
    mode=z%4
    if mode==0:
        # delete some comparisons from the transitive closure
        for _ in range(rng.randint(1,4)):
            j=rng.randrange(1,n);i=rng.randrange(j)
            P[j]&=~(1<<i)
    if mode==1:
        density=rng.uniform(.25,1)
        P=[sum(1<<i for i in range(j) if lev[i]==lev[j]-1 and rng.random()<density) for j in range(n)]
    if mode==2:
        for i in rng.sample(range(n),rng.randint(1,min(4,n))):
            a=rng.randrange(i+1);b=rng.randrange(i,n)
            P[i]&=(1<<a)-1
            for j in range(i+1,b+1):P[j]&=~(1<<i)
    if mode==3:
        # Attach a few elements to a disjoint pair of partially ordered components.
        n=min(n,15)
        density=rng.uniform(.2,.8)
        P=[sum(1<<i for i in range(j) if rng.random()<density) for j in range(n)]
    if rng.random()<.5:P=[0]+[(v<<1)|1 for v in P]
    g=gamma(P)
    if bad(g):
        print("NONREAL LIMIT",z,P,g,"n=",len(P),flush=True);break
    if time.monotonic()-start>210:print("time stop",z);break
else:print("No bad stable descent polynomial in 16000 trials")
print(bad.cache_info(),round(time.monotonic()-start,1))
```
