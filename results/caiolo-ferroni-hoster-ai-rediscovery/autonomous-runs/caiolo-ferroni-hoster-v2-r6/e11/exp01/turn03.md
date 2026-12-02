```python
from itertools import permutations
from collections import Counter, defaultdict
from functools import reduce
from operator import or_
import numpy as np
import sympy as sp

V = (1, 2, 4, 7, 3, 27, 8, 16)
U = (1, 2, 4, 3, 8, 16)
u = sum(1 << V.index(v) for v in U)
span = [frozenset({0})]
for s in range(1, 256):
    i = (s & -s).bit_length() - 1
    old = span[s ^ (1 << i)]
    span.append(old | {w ^ V[i] for w in old})
rank = [len(t).bit_length() - 1 for t in span]
cl = [sum(1 << i for i,v in enumerate(V) if v in t) for t in span]
flats = sorted(set(cl), key=lambda s:(rank[s],s))
assert rank[255] == 5
covers = {s:[t for t in flats if s & t == s and rank[t] == rank[s]+1]
          for s in flats}
chains = []
def visit(s, labels):
    if s == 255:
        chains.append(labels)
    for t in covers[s]:
        visit(t, labels + (t ^ s,))
visit(0, ())
print("flats by rank:",[sum(rank[f]==i for f in flats) for i in range(6)],
      "maximal chains:",len(chains))

# Compute every interval of mu, signed reverse characteristic kernel,
# reduced kernel, and its negative convolution inverse.
mu, bar, H = {}, {}, {}
for t in flats:
    for s in flats:
        if s & t != s:
            continue
        if s == t:
            mu[s,t],bar[s,t],H[s,t] = 1,(-1,),(1,)
            continue
        I = [w for w in flats if w != t and s & w == s and w & t == w]
        mu[s,t] = -sum(mu[s,w] for w in I)
        d = rank[t]-rank[s]
        k = [0]*(d+1)
        for w in I+[t]:
            k[rank[w]-rank[s]] += (-1)**d * mu[s,w]
        b = tuple(-sum(k[:i+1]) for i in range(d))
        assert tuple(k) == tuple((b[i-1] if i else 0)-(b[i] if i<d else 0)
                                 for i in range(d+1))
        bar[s,t] = b
    for s in flats:
        if s == t or s & t != s:
            continue
        h = [0]*(rank[t]-rank[s])
        for w in flats:
            if w == t or s & w != s or w & t != w:
                continue
            for i,a in enumerate(H[s,w]):
                for j,b in enumerate(bar[w,t]):
                    h[i+j] += a*b
        H[s,t] = tuple(h)

types = {0:0,1:1,2:2,4:3,5:4}
profiles = defaultdict(lambda:[0]*5)
for chain in chains:
    word = [(m & -m).bit_length()-1 for m in chain]
    asc = sum(1<<j for j in range(4) if word[j]<word[j+1])
    if asc in types:
        profiles[sum(1<<i for i in word)][types[asc]] += 1
print("basis profiles within U (omitted columns, A,b1,b2,b3,C):")
for s,p in sorted(profiles.items()):
    if s & u == s:
        print(tuple(v for j,v in enumerate(V) if (u^s) & (1<<j)),p)
prod = [0,0,0]
for s,l in profiles.items():
    for t,r in profiles.items():
        if s|t == u:
            prod[0] += l[1]*r[3]
            prod[1] += l[0]*r[4]
            prod[2] += sum(l[1:4])*sum(r[1:4])
print("exact union products b1*b3, AC, B^2:",prod)
A,p,q,r,C = map(sum,zip(*profiles.values()))
B = p+q+r
x = sp.symbols("x")
F = sp.Poly.from_list(list(reversed(H[0,255])),x)
assert F.as_expr().expand() == (A*(1+x)**4+B*x*(1+x)**2+C*x*x).expand()
print("global profile:",(A,p,q,r,C),"H* ascending:",H[0,255],
      "gamma discriminant:",B*B-4*A*C,"squarefree degree:",F.sqf_part().degree(),
      "distinct negative roots by Sturm:",F.count_roots(-sp.oo,0))

# Exhaust all 8! orders of this fixed ambient matroid. Encode bucket
# indices by order positions, dropping the least atom (in every basis).
ch = np.array(chains, dtype=np.int16)
orders = np.array(list(permutations(range(8))),dtype=np.int16)
masks = np.arange(256)
asc_type = np.array([types.get(i,-1) for i in range(16)])
order_counts = Counter()
by_size = defaultdict(Counter)
sizes = np.array([1+i.bit_count() for i in range(128)])
for offset in range(0,len(orders),96):
    o = orders[offset:offset+96]
    n = len(o)
    lab = np.zeros((n,256),dtype=np.int16)
    for j in range(7,-1,-1):
        lab = np.where(masks & (1<<o[:,j,None]),j,lab).astype(np.int16)
    w = lab[:,ch]
    asc = np.sum((w[:,:,1:]>w[:,:,:-1])*np.array([1,2,4,8]),axis=2)
    s = np.sum(1<<w,axis=2)>>1
    ty = asc_type[asc]
    idx = (np.arange(n)[:,None]*128+s)*5+ty
    t = np.bincount(idx[ty>=0],minlength=n*128*5).reshape(n,128,5)
    for j in range(7):
        a = t.reshape(n,-1,2,1<<j,5)
        a[:,:,1] += a[:,:,0]
    a,p,q,r,c = t.transpose(2,0,1)
    g = np.stack((p*r-a*c,(p+q+r)**2-4*a*c),axis=-1)
    for j in range(7):
        v = g.reshape(n,-1,2,1<<j,2)
        v[:,:,1] -= v[:,:,0]
    for j,name in enumerate(("strong","weak")):
        bad = g[:,:,j]<0
        order_counts[name] += int(np.any(bad,axis=1).sum())
        for size in range(5,9):
            by_size[name][size] += int(bad[:,sizes==size].sum())
print("orders with any failing bucket out of 40320:",dict(order_counts))
print("failing (order,bucket) pairs by union size:",dict(by_size))
```
