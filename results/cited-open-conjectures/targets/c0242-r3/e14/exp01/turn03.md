```python
from math import comb
from itertools import product
from collections import Counter, defaultdict
from functools import lru_cache
import importlib.util
import shutil
import numpy as np
from sympy import primerange

n, m = 8282, 8279
print("acceleration:", {s: bool(importlib.util.find_spec(s)) for s in ("numba","cffi")},
      "C++:", shutil.which("c++"), flush=True)

# The 12 projected seeds and their unique extensions through 8237 were
# established in turn 2. Keep all labels, including complementary labels.
labs = [(a,h,b,c) for a,h,b,c in product(range(2), range(2), (-1,0,1), range(2))
        if all((a ^ (h*i))+b in (0,1) for i in range(2))]
def base(k, lab):
    a,h,b,c = lab
    if 3*k < n:
        return a ^ (h*(k%2))
    if 3*(n-k) < n:
        return (a ^ (h*((k-8273)%2))) + b
    return c

def domain(p):
    a,r = divmod(m,p)
    return {j*p+i for j in range(a+1) for i in range(r+4)}

def bands(keys):
    out = []
    for k in sorted(keys):
        if out and k == out[-1][1]+1:
            out[-1][1] = k
        else:
            out.append([k,k])
    return out

# Packed four-component arithmetic. Each lane stays in [0,p), so there
# can be no carry between 16-bit lanes. Flag bit 15 means "subtract p".
rep = sum(1 << (16*u) for u in range(4))
flag = np.uint64(rep << 15)
def add(x,y,p):
    z = x+y
    overflow = ((z+np.uint64((32768-p)*rep)) & flag) >> np.uint64(15)
    return z-overflow*np.uint64(p)

def pack(v):
    return np.uint64(sum(int(t) << (16*u) for u,t in enumerate(v)))

def subset(cols,p,neg=False):
    arr = np.zeros(1 << len(cols),dtype=np.uint64)
    for i,c in enumerate(cols):
        w = pack([(-x if neg else x)%p for x in c])
        size = 1 << i
        arr[size:2*size] = add(arr[:size],w,p)
    return arr

@lru_cache(maxsize=3)
def columns(p):
    a,r = divmod(m,p)
    weights = [0]*(n+1)
    # Recurrence for the binomial row avoids constructing large exact binomials.
    coeff = 1
    for i in range(r+1):
        for j in range(a+1):
            weights[j*p+i] = ((-1)**(a-j+r-i)*comb(a,j)*coeff)%p
        if i<r:
            coeff = coeff*(r-i)*pow(i+1,-1,p)%p
    return {k:tuple(weights[k-u] if k>=u else 0 for u in range(4))
            for k in domain(p)}

known = set(range(46)) | set(range(4127,4156)) | set(range(8237,n+1))
states = [(lab, frozenset()) for lab in labs]  # deviations from the specified base
ps = {int(p): domain(int(p)) for p in primerange(2900,8237)
      if p < 4127 or 4140 < p}

def advance(p):
    global states
    C = columns(p)
    new = sorted(C.keys()-known)
    old = sorted(C.keys()&known)
    cut = len(new)//2
    L,R = new[:cut],new[cut:]
    sums = subset([C[k] for k in L],p)
    order = np.argsort(sums, kind="stable")
    ss = sums[order]
    negs = subset([C[k] for k in R],p,True)
    targets = defaultdict(list)
    for lab,delta in states:
        oldbits = [k for k in old if base(k,lab) ^ (k in delta)]
        t = pack([(-sum(C[k][u] for k in oldbits))%p for u in range(4)])
        targets[int(t)].append((lab,delta))
    after = []
    for t,parents in targets.items():
        for start in range(0,len(negs),1<<17):
            q = add(negs[start:start+(1<<17)],np.uint64(t),p)
            pos = np.searchsorted(ss,q)
            ix = np.flatnonzero(ss[np.minimum(pos,len(ss)-1)] == q)
            for i in ix:
                lo = int(pos[i])
                hi = int(np.searchsorted(ss,q[i],side="right"))
                for li in order[lo:hi]:
                    word = int(li) | ((start+int(i)) << cut)
                    for lab,delta in parents:
                        d = frozenset(k for j,k in enumerate(new)
                                      if ((word>>j)&1) != base(k,lab))
                        after.append((lab,delta|d))
    states = after
    known.update(new)
    return len(new)

steps = 0
while ps:
    p = min(ps,key=lambda q:(len(ps[q]-known),-q))
    width = len(ps[p]-known)
    if width>40:
        print("first unprocessed prime",p,"width",width,flush=True)
        break
    before = len(states)
    got = advance(p)
    assert got == width
    ps.pop(p)
    steps += 1
    if width>=28 or len(states)!=before or steps%20==0:
        print(steps,p,width,"states",len(states),"off-base",sum(bool(d) for _,d in states),
              flush=True)
print("domain",bands(known),"per-label counts",sorted(Counter(l for l,_ in states).items()))
print("any non-base survivors:",[(l,sorted(d)) for l,d in states if d][:12])

# Determine whether more Lucas-prime rows, beyond the two-stride
# schedule, already constrain a wholly known set or the next hard join.
def lucas_support(p):
    q,v=m,{0}
    pw=1
    while q:
        q,r=divmod(q,p)
        v={k+j*pw for k in v for j in range(r+1)}
        pw*=p
    return {k+u for k in v for u in range(4)}

if ps:
    nextdom = known|ps[p]
    ranked = []
    for s in primerange(2,2900):
        s=int(s)
        d=lucas_support(s)
        ranked.append((len(d-known), len(d-nextdom), s))
    print("extra sparse rows: (fresh now, fresh after next join, prime)",
          sorted(ranked)[:22])
```
