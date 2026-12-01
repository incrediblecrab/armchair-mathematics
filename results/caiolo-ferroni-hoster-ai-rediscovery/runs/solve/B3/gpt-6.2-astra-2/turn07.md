```python
from itertools import permutations, product, combinations_with_replacement
from math import comb
from functools import lru_cache
import sympy as sp
@lru_cache(None)
def gam(weights):
    n=len(weights)+1
    @lru_cache(None)
    def rec(mask,last,asc):
        if not mask:return (1,)
        g=[0]*((n-1)//2+1)
        m=mask
        while m:
            bit=m&-m;m-=bit;j=bit.bit_length()-1
            up=int(last<j)
            if up and (asc or mask==bit):continue
            power=((~mask)&((1<<n)-1))>>(j+1)
            w=(weights+(1,))[j]**power.bit_count()
            for a,c in enumerate(rec(mask-bit,j,up)):
                if c:g[a+up]+=w*c
        return tuple(g)
    return rec((1<<n)-1,n,0)
t=sp.symbols('t')
def check(h):
    p=sp.Poly.from_list(h[::-1],t).sqf_part()
    return p.degree(),p.count_roots(-sp.oo,0)
w=(65536,65536,4294967296,65536,4294967296,4294967296,65536,4294967296,65536)
h=gam(w)
print('candidate first digits',str(h[0])[:20],str(h[-1])[:20], 'count',check(h))
# Exact signed margin across (potentially unrealizable) cone patterns of small rank
for n in [5,6]:
    best=(1,None); admiss=(1,None)
    for w in product([1,2,4,64,2**24],repeat=n-1):
        a,b,c=gam(w)
        d=b*b-4*a*c
        s=d/(b*b)
        if s<best[0]:best=s,w
        sub=tuple(x for x in w if x!=1)
        if sub==tuple(sorted(sub,reverse=True)) and s<admiss[0]:admiss=s,w
        if d<0:print('negative',w,(a,b,c));break
    print(n,best,admiss)
```
