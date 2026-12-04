```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb
from pathlib import Path

src = r'''
from itertools import combinations, permutations
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb
E=255
bits=lambda f:[1<<i for i in range(8) if f>>i&1]
sub=lambda p,b:p&b==p
def rf(s):
    v=[i for i in range(1,8) if s>>(i-1)&1]
    span={0}
    for i in v: span|={a^i for a in span}
    return min(3,span.__len__().bit_length()-1+int(bool(s&128)))
rk=[s.bit_count()+rf(E^s)-3 for s in range(256)]
fl=[f for f in range(256) if all(rk[f]<rk[f|i] for i in bits(E^f))]
by=[[f for f in fl if rk[f]==k] for k in range(6)]
P,L,R,H=by[1:5]
proper=L+R+H
inter={(p,b):[g for g in fl if g!=p and g!=b and sub(p,g) and sub(g,b)] for p in fl for b in fl if p!=b and sub(p,b)}
def pencil_step(flag,l):
    chain=(0,)+flag+(E,)
    for p,b in zip(chain,chain[1:]):
        if sub(l,b):
            i=(l&~p)&-(l&~p)
            return [tuple(sorted(flag+(g,),key=lambda f:rk[f])) for g in inter[p,b] if g&i and not sub(l,g)]
def gaprow(flag):
    chain=(0,)+flag+(E,)
    (p,b),=[(p,b) for p,b in zip(chain,chain[1:]) if rk[b]-rk[p]==2]
    c=Counter({b:1,p:len(inter[p,b])-1})
    c.subtract(inter[p,b])
    return {f:v for f,v in c.items() if rk[f]>=2 and v}
@lru_cache(None)
def expand(pencils):
    if not pencils:return {():1}
    d=Counter()
    for flag,v in expand(pencils[:-1]).items():
        for F in pencil_step(flag,pencils[-1]):d[F]+=v
    return d
def cutgen():
    cuts=set()
    cnt=0
    for T in combinations(L,3):
        c=Counter()
        for flag,v in expand(T).items():
            for f,w in gaprow(flag).items():c[f]+=v*w
        t=tuple(sorted((f,w) for f,w in c.items() if w))
        if t:
            cnt+=1; cuts.add(t)
    return cnt,sorted(cuts)
cnt,cuts=cutgen()
def bpoly(t,k):
    n=1
    for j in range(k):n=n*(t-j)//(j+1)
    return n
def eul(z):
    a=z[E]
    e=bpoly(a-1,4)-sum(bpoly(z[h],4) for h in H)
    for r in R:
        hs=[h for h in H if sub(r,h)]
        for k in range(3,z[r]+1):
            e+=comb(k-1,2)*(1-a+k+sum(z[h]-k for h in hs))
    for l in L:
        rs=[r for r in R if sub(l,r)]
        hs=[h for h in H if sub(l,h)]
        for k in range(2,z[l]+1):
            n=k-a+sum(z[r]-k for r in rs)
            e-=(k-1)*(bpoly(n+2,2)-sum(bpoly(z[h]-k-sum(z[r]-k for r in rs if sub(r,h)),2) for h in hs))
    return e
tri=[t for t in combinations(R,3) if all(rk[i|j]==5 for i,j in combinations(t,2))]
'''
Path("slice8.py").write_text(src)
exec(src)
print("flats",[(len(f),Counter(x.bit_count() for x in f)) for f in by])
print("curves",cnt,len(cuts),Counter((dict(t).get(E,0),len(t)) for t in cuts))
print("triples",len(tri),"intervals",len(inter))
for l in L[::7]:
    print(l,Counter((rk[g],g.bit_count()) for g in fl if sub(l,g)))
for q in (1,2,3):
    A=11
    rr=[7,25,42]
    z={g:q*max(0,(g&A).bit_count()-1)+(3-q)*sum(sub(r,g) for r in rr)+(q-1)*(g==E) for g in fl}
    print("control",q,z[E],eul(z))
```
