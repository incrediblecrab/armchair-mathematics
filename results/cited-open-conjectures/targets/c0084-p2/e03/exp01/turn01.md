```python
from collections import defaultdict, Counter
from ctypes.util import find_library
from importlib.util import find_spec
from itertools import combinations
from shutil import which

print("Exact solver backends:",
      {s: (find_spec(s) is not None, find_library(s), which(s))
       for s in ("islpy", "isl", "z3", "cvc5")}, flush=True)

N = 26
pairs = list(combinations(range(3), 2))
def simple(u, s):
    a,b,c = u
    return ((c-3,b,a+3), (b,a,c), (a,c,b))[s]

def bounds(w):
    L = tuple(min(v + 3*(j<i) for j,v in enumerate(w)) for i in range(3))
    U = tuple(max(v - 3*(j>i) for j,v in enumerate(w)) for i in range(3))
    return L,U

def pair_counts(u,L,U):
    out = []
    for a,b in pairs:
        k0 = max((L[a]-u[b]+2)//3, (u[a]-U[b]+2)//3)
        k1 = min((U[a]-u[b])//3, (u[a]-L[b])//3)
        out.append(max(0,k1-k0+1))
    return tuple(out)

def desc(u):
    a,b,c = u
    return int(c>a+3) | (int(a>b)<<1) | (int(b>c)<<2)

def bits(mask):
    while mask:
        low = mask & -mask
        yield low.bit_length()-1
        mask ^= low

W = [(1,2,3)]
index = {W[0]:0}
length = [0]
parent = [None]
for i,u in enumerate(W):
    if length[i] == N:
        break
    for s in range(3):
        v = simple(u,s)
        if v not in index:
            index[v] = len(W)
            W.append(v)
            length.append(length[i]+1)
            parent.append((i,s))

ideals = [1]
for i in range(1,len(W)):
    p,s = parent[i]
    I = ideals[p]
    B = I
    for j in bits(I):
        B |= 1 << index[simple(W[j],s)]
    ideals.append(B)

res = [tuple(v%3 for v in u) for u in W]
group = defaultdict(int)
for i,u in enumerate(W):
    for c in range(3):
        group[c,u[c],res[i]] |= 1<<i
adj = []
for i,u in enumerate(W):
    g = 0
    for a,b in pairs:
        c = 3-a-b
        r = list(res[i])
        r[a],r[b] = r[b],r[a]
        g |= group[c,u[c],tuple(r)]
    adj.append(g)

D = list(map(desc,W))
retains = [sum(1<<i for i,d in enumerate(D) if d&j == j) for j in range(8)]
higher = [sum(1<<i for i,l in enumerate(length) if l>k) for k in range(N+1)]
stats = Counter()
byD = Counter()
first = {}
for wi,w in enumerate(W):
    L,U = bounds(w)
    I = ideals[wi]
    box = sum(1<<i for i,(a,b,c) in enumerate(W)
              if L[0]<=a<=U[0] and L[1]<=b<=U[1] and L[2]<=c<=U[2])
    assert box == I, (w,L,U)
    deg = {}
    pos = belowpos = 0
    for i in bits(I):
        n = (I & adj[i]).bit_count()
        assert sum(pair_counts(W[i],L,U)) == n >= length[wi]
        deg[i] = n
        if n>length[wi]:
            pos |= 1<<i
            belowpos |= ideals[i]
    stats["tops"] += 1
    stats["comparable"] += len(deg)
    stats["zero"] += len(deg)-pos.bit_count()
    for i in bits(belowpos & ~pos):
        d = D[i]&D[wi]
        ys = adj[i] & higher[length[i]] & pos
        ok = ys & retains[d]
        stats["zero_with_positive_above"] += 1
        byD[d.bit_count()] += 1
        stats["eligibility_removes_some"] += (ok != ys)
        stats["exactly_one_eligible_positive"] += (ok.bit_count()==1)
        if not ok:
            z = next(j for j in bits(pos) if ideals[j] & (1<<i))
            print("COUNTEREXAMPLE", "x,z,w",W[i],W[z],w,"D-mask",d,
                  "length(w)",length[wi],"degrees",deg[i],deg[z],
                  "eligible neighbors",
                  [(W[j],deg[j]) for j in bits(adj[i]&higher[length[i]]&I&retains[d])])
            raise SystemExit
        if ok != ys and d not in first:
            first[d] = (w,W[i],length[wi],ys.bit_count(),ok.bit_count())
print("All tops through length",N,dict(stats))
print("Zero with positivity above by size of common descent set:",dict(byD))
print("First strict eligibility losses by descent mask (w,x,length,#positive,#eligible):",first)
```
