```python
# Iterated projective cones allow different densities at different ranks.
# C_q(M) consists of a new apex and all q non-apex points on each line
# from it to a point of M, over F_q. A layer q=1 means adding a coloop.
# Flat types are subsets of the layers: skipping layer j in a rank-k base
# flat gives q_j^k possible graph lifts, keeping it gives just one flat.
# Thus the flag h-vector is a weighted descent-set enumerator: sort the
# layers decreasingly inside each unspecified rank block to see this by
# flag f-vector inclusion-exclusion. Relative to |mu|, a permutation has
# weight prod_j q_j^(-number of smaller letters after j); its actual
# descents are the missing ranks. Use exact arithmetic on grouped terms.
import itertools, math, random, time
from functools import cache
import numpy as np
import sympy as sp
x=sp.Symbol('x')
@cache
def terms(r):
    # q_1 never matters. Group by Lehmer code on the retained permutations.
    out=[[] for _ in range((r-1)//2+1)]
    for w in itertools.permutations(range(r)):
        d=tuple(i for i in range(r-1) if w[i]>w[i+1])
        if r-2 in d or any(b==a+1 for a,b in zip(d,d[1:])):continue
        pos={v:i for i,v in enumerate(w)}
        e=tuple(sum(pos[i]<pos[j] for i in range(j)) for j in range(1,r))
        out[len(d)].append(e)
    return out
def gamma(Q):
    out=[]
    for group in terms(len(Q)+1):
        pp=group
        # descending Horner contraction by the last variable
        m=dict.fromkeys(pp,1)
        for q in reversed(Q):
            n={}
            powers=[q**j for j in range(len(next(iter(m)) )+1)]
            for a,c in m.items():
                b=a[:-1];n[b]=n.get(b,0)+powers[a[-1]]*c
            m=n
        out.append(m[()])
    return out
def real(g):
    if len(g)==3:return g[1]**2>=4*g[0]*g[2]
    p=sp.Poly.from_list(g[::-1],x)
    return all(t.count_roots(-sp.oo,0)==t.degree() for t,e in p.sqf_list()[1])
def legal(qs): # a common characteristic; successive extension degrees divide
    last=1
    for q in qs:
        if q==1:continue
        if q&(q-1):return False
        d=q.bit_length()-1
        if d%last:return False
        last=d
    return True
start=time.monotonic();bad=None;tests=0;random.seed(991)
print("PG(4,2) gamma check",gamma((2,2,2,2)),flush=True)
for r in (5,6,7,8):
    seen=set()
    for _ in range(1800 if r<8 else 400):
        q=[];d=random.choice([1,2,3,4,8])
        for j in range(1,r):
            if random.random()<.30:d=min(d*random.choice([1,2,3]),72) if 72%d==0 else d
            q.append(random.choice([1,1,1<<d,1<<d]))
        q=tuple(q)
        if not legal(q) or q in seen:continue
        seen.add(q);g=gamma(q);tests+=1
        if not real(g):bad=(q,g);break
        if time.monotonic()-start>210:break
    if bad or time.monotonic()-start>210:break
print("Iterated cones",tests,"last rank",r,"failure",bad)
```
