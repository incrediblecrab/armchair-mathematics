```python
from collections import defaultdict, Counter
from functools import lru_cache
from fractions import Fraction
from math import comb, lcm

masks = [[s for s in range(16) if s.bit_count() == j] for j in range(5)]
four = defaultdict(set)
for t in range(65536):
    c = [(t >> i) & 1 for i in range(16)]
    for bit in (1, 2, 4, 8):
        for i in range(16):
            if bit & i:
                c[i] -= c[i ^ bit]
    if c[15] == 0:
        four[tuple(c[s] for s in masks[3])].add(
            (tuple(c[s] for s in masks[2]),
             tuple(sum(c[s] for s in masks[j]) for j in range(4))))
def glue(a,b):
    assert a[3] == b[3]
    return (a[0],) + tuple(a[j]+b[j-1]-a[j-1] for j in range(1,4))
five = defaultdict(set)
for top, rows in four.items():
    for A,a in rows:
        for B,b in rows:
            five[top + tuple(y-x for x,y in zip(A,B))].add(glue(a,b))
allq = sorted({glue(a,b) for rows in five.values() for a in rows for b in rows})
del four, five

def trim(a):
    while len(a)>1 and a[-1]==0:
        a.pop()
    return tuple(a)
def mul(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                c[i+j]+=x*y
    return c
def compose(q,u):
    v=[q[-1]]
    for x in reversed(q[:-1]):
        v=mul(v,u)
        v[0]+=x
    return trim(v)

@lru_cache(None)
def scale(m,D):
    ch=[comb(m,j) for j in range(D+1)]
    h=lcm(*ch)
    return h,tuple(h//t for t in ch)

def minimum(u,k):
    D=len(u)-1
    # 4^D u(1/4+p/2), in powers of p
    c=[(1<<j)*sum(u[i]*comb(i,j)*(4**(D-i)) for i in range(j,D+1))
       for j in range(D+1)]
    def bad(m):
        h,w=scale(m,D)
        den=h*4**D
        v=[x*y for x,y in zip(c,w)]
        for r in range(m+1):
            if not 0<=v[0]<=den:
                return r,Fraction(v[0],den)
            for j in range(D):
                v[j]+=v[j+1]
        return None
    if bad(D) is None:
        return D,None
    lo,hi=D,min(2*D,6**k)
    while bad(hi) is not None:
        assert hi<6**k
        lo,hi=hi,min(2*hi,6**k)
    while hi-lo>1:
        m=(lo+hi)//2
        if bad(m) is None:
            hi=m
        else:
            lo=m
    return hi,bad(lo)

seed=[trim(list(q)) for q in allq]
assert len(seed)==106
u={q:(0,1) for q in seed}
for k in range(1,5):
    rows=[]
    for q in seed:
        u[q]=compose(q,u[q])
        m,b=minimum(u[q],k)
        rows.append((m,q,b))
    worst=max(m for m,_,_ in rows)
    winners=[(q,b) for m,q,b in rows if m==worst]
    balanced=[m for m,q,_ in rows if sum(Fraction(c,2**i) for i,c in enumerate(q))==Fraction(1,2)]
    print("k",k,"worst",worst,"ratio",Fraction(worst,3**k),"ties",len(winners),
          "balanced max",max(balanced),"witness (q; r,b_r at m-1)",winners[0],flush=True)
    print("histogram",sorted(Counter(m for m,_,_ in rows).items()),flush=True)
    if k==1:
        print("degree-sensitive worst by diagonal degree",
              [(d,max(m for m,q,_ in rows if len(q)==1+d)) for d in range(4)],flush=True)
```
