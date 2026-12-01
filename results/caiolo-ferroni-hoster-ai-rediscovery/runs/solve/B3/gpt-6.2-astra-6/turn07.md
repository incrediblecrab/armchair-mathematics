```python
from functools import lru_cache
import sympy as sp
from math import gcd
from functools import reduce
from itertools import product
@lru_cache(None)
def steps(d,aff):
    out=[]
    for mask in range(1<<d):
        R=[j+1 for j in range(d) if mask>>j&1]
        terms=[]
        for i in range(len(R)+1):
            if aff and i<len(R) and R[i]==1:continue
            B=R[:i]+[x-1 for x in R[i:]]
            t=sum(1<<(x-1) for x in set(B) if 0<x<d)
            terms.append((t,R[i-1] if i else 0))
        out.append(terms)
    return out
def make(params):
    flags=[1];d=1
    for q,aff,cut in params:
        Q=[q**j for j in range(d+1)]
        flags=[sum(flags[t]*Q[j] for t,j in terms) for terms in steps(d,aff)[:1<<(d-cut)]]
        d+=1-cut
    h=flags.copy()
    for i in range(d-1):
        for m in range(1<<(d-1)):
            if m>>i&1: h[m]-=h[m^(1<<i)]
    gamma=[0]*((d+1)//2)
    for m in range(1<<(d-2)):
        if not m&(m>>1):gamma[m.bit_count()]+=h[-1-m]
    return gamma
s=[(4,0,0),(1,0,0),(1,0,0),(4,1,0),(1,0,0),(4,1,0),(16,1,0),(65536,0,0),(1,0,1),(1,0,1),(2**64,1,1),(2**64,0,2),(2**64,0,0)]
x=sp.symbols('x')
def check(s,verbose=False):
    a=make(s); v=reduce(gcd,a);a=[b//v for b in a]
    p=sp.Poly.from_list(a[::-1],x)
    n=p.count_roots(-sp.oo,0)
    if verbose:
        print('digits',list(map(lambda x:len(str(x)),a)),'lg ratios',[round(float(sp.log(b/c,10)),2) for b,c in zip(a,a[1:])], 'real',n,'degree',p.degree(),flush=True)
    return n<p.sqf_part().degree()
print('original:',check(s,True))
for base in [2,3,4,8,16,256]:
    for q in [base,base**2,base**4,base**8,base**16]:
        v=[(1 if p==1 else (q if i>=10 else base),a,c) for i,(p,a,c) in enumerate(s)]
        if check(v): print('smaller exact failure',v,flush=True);quit()
print('no smaller exact failure')
```

