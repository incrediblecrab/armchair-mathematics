```python
from itertools import permutations, combinations
from collections import Counter
from math import factorial, prod

n = 16
I = tuple(range(n))
def cycles(*words):
    a = list(I)
    for w in words:
        for i, j in zip(w, w[1:] + w[:1]):
            a[i] = j
    return tuple(a)

W = [(0,) + z for z in permutations((1, 2, 3))]
C = [cycles(w) for w in W]
T = [cycles((i,j)) for i,j in combinations(I,2)]
def mul(a,b):
    return tuple(b[i] for i in a)
def inv(a):
    s = list(I)
    for i,j in enumerate(a):
        s[j] = i
    return tuple(s)
bad = {mul(s,t) for s in T for t in T if s != t}
assert len(bad) == 2*560 + 3*1820
def center(w, kind, a, b=None):
    if kind == 4:
        return cycles(w, (a,b))
    return cycles(w[:kind+1]+(a,)+w[kind+1:])
for w,c in zip(W,C):
    gen = {center(w,k,p) for k in range(4) for p in range(4,16)}
    gen |= {center(w,4,p,q) for p,q in combinations(range(4,16),2)}
    assert gen == {mul(t,c) for t in T} - bad
print("rows in order:", W, "eligible per row:", len(gen))

# A complete pair test: k<4 inserts after w[k], k=4 is an exterior edge.
# Outside supports of two centers are determined up to relabeling by their overlap.
summary = Counter()
for i,j in combinations(range(6),2):
    for k in range(5):
        for l in range(5):
            a = (4,5) if k==4 else (4,)
            m = 1+(l==4)
            for h in range(min(len(a),m)+1):
                b = a[:h] + tuple(range(6,6+m-h))
                x = center(W[i],k,*a)
                y = center(W[j],l,*b)
                summary[(k==4,l==4,h)][0:0] if False else None
                summary[(("E" if k==4 else "S")+("E" if l==4 else "S"), h,
                         mul(x,inv(y)) in bad)] += 1
print("pair cases (E=edge,S=singleton, overlap, forbidden):", sorted(summary.items()))

# Each exterior vertex is encoded by the mask of its incident labeled rows.
# The sorted multiset of masks is a complete invariant under S_12.
def extend_edges(z,i):
    v = list(z) + [0,0]
    seen = set()
    for a,b in combinations(range(len(v)),2):
        key = tuple(sorted((v[a],v[b])))
        if key in seen: continue
        seen.add(key)
        if v[a] & v[b]: continue  # would reuse an earlier edge
        w = v.copy()
        w[a] |= 1<<i
        w[b] |= 1<<i
        yield tuple(sorted(x for x in w if x))
Z = {()}
for i in range(6):
    Z = {z1 for z in Z for z1 in extend_edges(z,i)}
    print("distinct-edge prefixes",i+1,len(Z))
ext_hist = Counter(map(len,Z))
print("no-5 orbit counts under outside relabeling, by used vertices:", sorted(ext_hist.items()))

actions = []
for p in permutations(range(4)):
    idx = []
    for w in W:
        v = tuple(p[t] for t in w)
        a = v.index(0)
        idx.append(W.index(v[a:]+v[:a]))
    actions.append([sum(1<<idx[i] for i in range(6) if m>>i&1) for m in range(64)])
hist = Counter()
remaining = Z.copy()
while remaining:
    z = remaining.pop()
    orbit = {tuple(sorted(f[m] for m in z)) for f in actions}
    remaining.difference_update(orbit)
    hist[len(z)] += 1
assert sum(ext_hist.values()) == len(Z)
print("no-5 orbit counts under S4 x S12:",sorted(hist.items()),"total",sum(hist.values()))

# Forecast the sizes of the small-row modular tests. Delete unmarked
# letters from marked cycles: their ordered gaps have total length r.
def parts(s, hi):
    if not s:
        yield ()
    for h in range(1,min(hi,s)+1):
        for t in parts(s-h,h): yield (h,)+t
from math import comb
for m in (4,5):
    u = n-m
    ans = Counter()
    for r in range(u+1):
        for part in parts(u-r,u-r):
            z = prod(h**v*factorial(v) for h,v in Counter(part).items())
            size = factorial(u)//z
            for cap in (12,66,120,500,2000):
                if size<=cap:
                    # Exactly half of permutations of the m marked letters
                    # give odd total parity, for every fixed gap/partition.
                    ans[cap] += factorial(m)//2 * comb(r+m-1,m-1)
    print("odd orbit rows by size cap, markers",m,sorted(ans.items()))
```
