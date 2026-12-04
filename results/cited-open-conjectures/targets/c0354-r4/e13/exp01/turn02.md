```python
from math import comb
from functools import cache
from hashlib import sha256
from time import monotonic
from fractions import Fraction
import numpy as np

start = monotonic()
s = 10
us = np.arange(1024)
pc = np.array([u.bit_count() for u in range(1024)], dtype=np.int16)
H = np.zeros((1024, 1024), dtype=np.int16)
for k in range(1, 11):
    c = pc[us >> (10-k)]
    np.maximum(H, c[:, None] + c - k, out=H)
Z = H + 10 - pc[:, None] - pc

layers = [(u,a,b) for u in range(1024) for a in range(5) for b in range(5-a)
          if 2*a <= H[u,u] and 2*b <= Z[u,u]]
U,A,B = np.asarray(layers, dtype=np.int16).T
N = len(layers)
groups = {}
reps = []
group_id = []
for k,(u,a,b) in enumerate(layers):
    bad = ((H[u,U] < a+A) | (Z[u,U] < b+B) |
           ((u == U) & (np.maximum(a,A) + np.maximum(b,B) > 4)))
    assert not bad[k]
    key = np.packbits(bad, bitorder='little').tobytes()
    if key not in groups:
        groups[key] = len(reps)
        reps.append(k)
    group_id.append(groups[key])

R = len(reps)
conf = np.stack([np.unpackbits(np.frombuffer(key,dtype=np.uint8),
                              bitorder='little')[reps] for key in groups]).astype(bool)
assert not conf.diagonal().any() and np.array_equal(conf,conf.T)
deg = list(map(int, conf.sum(axis=1)))
seeds = sorted(range(R), key=lambda x:(deg[x],x))
ab = [(a,b) for a in range(5) for b in range(5-a)]
mult = np.zeros((R,len(ab)),dtype=np.int64)
for g,(_,a,b) in zip(group_id,layers):
    mult[g,ab.index((a,b))] += 1
print("layers, classes, conflict edges:",N,R,sum(deg)//2,flush=True)

@cache
def K(d,t):
    h,f = divmod(d-t,2)
    return 2**f * sum(comb(d-f,j) for j in range(h+1))

# Precisely the survivor intervals from the all-parameter filter.
pmax = [18,22,25,27,29,25,25,25,25,25,25,26,22,21,20,20,20,19]
pairs = sorted((p,q) for q,hi in enumerate(pmax,2) for p in range(q,hi+1))
assert len(pairs)==248

class Cover:
    def __init__(self,p,q):
        wt = [comb(p,a)*comb(q,b) for a,b in ab]
        w = list(map(int,mult @ np.array(wt,dtype=np.int64)))
        order = sorted(range(R),key=lambda x:(-w[x],deg[x],x))
        inv = {x:i for i,x in enumerate(order)}
        self.w = [w[x] for x in order]
        self.bits = [1<<i for i in range(R)]
        self.all = (1<<sum(x>0 for x in w))-1
        self.seeds = [inv[x] for x in seeds if w[x]]
        self.nb = [int.from_bytes(row,'little') for row in
                   np.packbits(conf[np.ix_(order,order)],axis=1,bitorder='little')]
        tc = [j for j,(a,b) in enumerate(ab) if a+b==4 and wt[j]]
        self.top = sum(self.bits[inv[x]] for x in range(R) if any(mult[x,j] for j in tc))
        self.m = max(K(p+d,p)*K(q+10-d,q) for d in range(11))

    def price(self,active):
        rem = self.w.copy()
        bits,nb = self.bits,self.nb
        total = 0
        for u in self.seeds:
            while active & bits[u]:
                clique = [u]
                amt = rem[u]
                cand = active & nb[u]
                while cand:
                    v = (cand & -cand).bit_length()-1
                    clique.append(v)
                    amt = min(amt,rem[v])
                    cand &= nb[v]
                assert amt>0
                total += amt
                for v in clique:
                    rem[v] -= amt
                    if rem[v]==0:
                        active ^= bits[v]
        assert not active
        return total

base = {}
for p,q in pairs:
    c = Cover(p,q)
    base[p,q] = c.price(c.all),c.m

pending = [k for k,(b,m) in base.items() if b>m]
print("unbranched: certified, unresolved, exact-bound ties, elapsed:",
      248-len(pending),len(pending),sum(b==m for b,m in base.values()),
      round(monotonic()-start,2),flush=True)
print("base transcript SHA256:",sha256(''.join(f"{p},{q},{b},{m}\n"
      for (p,q),(b,m) in sorted(base.items())).encode()).hexdigest(),flush=True)
print("worst unbranched (p,q,bound,M):",
      [(p,q,*base[p,q]) for p,q in sorted(pending,
       key=lambda k:Fraction(*base[k]), reverse=True)[:12]],flush=True)

def branch(c,root_bound,limit=96):
    calls = 0
    def visit(active,fixed,bound=None):
        nonlocal calls
        calls += 1
        if bound is None:
            bound = fixed + c.price(active)
        t = active & c.top
        if bound<=c.m or not t or calls>=limit or monotonic()-start>256:
            return bound
        bit = t & -t
        v = bit.bit_length()-1
        rest = active ^ bit
        inc = visit(rest & ~c.nb[v],fixed+c.w[v])
        if inc>c.m:
            return bound
        exc = visit(rest,fixed)
        return min(bound,max(inc,exc))
    return visit(c.all,0,root_bound),calls

res = {k:(b,m,0) for k,(b,m) in base.items()}
for p,q in sorted(pending,key=lambda k:(Fraction(*base[k]),k)):
    if monotonic()-start>255:
        break
    c = Cover(p,q)
    ub,calls = branch(c,base[p,q][0])
    res[p,q] = ub,c.m,calls
left = sorted(k for k,(b,m,_) in res.items() if b>m)
print("after top branching: certified, unresolved, total branch nodes, elapsed:",
      248-len(left),len(left),sum(z for _,_,z in res.values()),round(monotonic()-start,2))
print("unresolved by q (actual p values):",
      {q:[p for p,qq in left if qq==q] for q in sorted({q for p,q in left})})
print("closest certified (p,q,bound,M,nodes):",
      [(p,q,*res[p,q]) for p,q in sorted((k for k in res if res[k][0]<=res[k][1]),
       key=lambda k:(Fraction(res[k][0],res[k][1]),k),reverse=True)[:12]])
print("branch summary SHA256:",sha256(''.join(f"{p},{q},{b},{m},{z}\n"
      for (p,q),(b,m,z) in sorted(res.items())).encode()).hexdigest())
```
