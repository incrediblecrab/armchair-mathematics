```python
from itertools import product
from collections import Counter, defaultdict
from math import comb
from sympy import primerange

n = 8199
p0 = 8191
order = n - 3

def canonical(d):
    return tuple(-x for x in d) if next((x for x in d if x), 0) < 0 else tuple(d)

# Compute the actual forward-difference coefficients, including both endpoints.
c = 1
rows = {p: [] for p in (2, p0)}
for j in range(order + 1):
    for p, row in rows.items():
        w = (-c if j & 1 else c) % p
        if w:
            row.append((j, w))
    if j < order:
        c = c * (order - j) // (j + 1)

assert rows[2] == [(0, 1), (4, 1), (8192, 1), (8196, 1)]
assert rows[p0] == sorted(
    (offset + j, s * (-1)**(5-j) * comb(5, j) % p0)
    for offset, s in ((0, -1), (p0, 1)) for j in range(6)
)

zs = Counter()
for start in product((-1, 0, 1), repeat=5):
    z = list(start)
    for _ in range(4):
        z.append(sum((-1)**j * comb(5, j) * a for j, a in enumerate(z[-5:])))
        if abs(z[-1]) > 1:
            break
    if len(z) == 9 and abs(z[-1]) <= 1:
        zs[tuple(z)] += 1
assert set(zs) == {(x,)*9 for x in (-1, 0, 1)}

# Independent exhaustive check on all 2^18 low/high endpoint assignments.
bits = list(product((0, 1), repeat=9))
def signatures(b, high):
    return tuple(
        sum(w*b[t+j-(p0 if high else 0)] for j, w in rows[p]
            if (j >= p0) == high) % p
        for p in (2, p0) for t in range(4)
    )
high_by_sig = defaultdict(list)
for h in bits:
    high_by_sig[signatures(h, True)].append(h)
counts = Counter()
for l in bits:
    target = tuple(-v % p for v, p in zip(signatures(l, False), (2,)*4+(p0,)*4))
    for h in high_by_sig[target]:
        counts[canonical(tuple(a-b for a,b in zip(l, reversed(h))))] += 1

heads = [(0,0,0,0,0), (0,1,0,-1,0)] + [(0,x,1,x,0) for x in (-1,0,1)]
expected = {(1,)*9} | {canonical(h + tuple(-v for v in h[3::-1])) for h in heads}
assert set(counts) == expected
print("exact endpoint assignments by normalized seed:", sorted(counts.items()))
print("bounded fifth-difference words:", sorted(zs))

cuts = [n-int(p) for p in reversed(list(primerange(n//2+1, n+1)))]
gaps = [(b-a,a,b) for a,b in zip(cuts,cuts[1:])]
print("cuts:", len(cuts), "first/last:", (cuts[0],cuts[-1]), "unconstrained tail:", n//2-cuts[-1])
print("gaps >= 24 (gap, previous cut, cut):", [g for g in gaps if g[0]>=24])
print("cuts near previously reported bottleneck:", [r for r in cuts if 2500 <= r <= 2670])

def weights(r):
    p = n-r
    a = 1
    row = []
    for k in range(r+1):
        row.append((a, a*(n-2*k)**2 % p))
        if k < r:
            a = -a*(r-k)*pow(k+1,-1,p) % p
    return row

def sums(ws,p):
    out = [(0,0,())]
    for a,b in ws:
        out = [((u+d*a)%p,(v+d*b)%p,ds+(d,))
               for u,v,ds in out for d in (-1,0,1)]
    return out

front = sorted(counts)
for r in cuts:
    p = n-r
    m = len(front[0])
    w = weights(r)
    if r+1 == m:
        assert all(all(sum(d*v[j] for d,v in zip(ds,w))%p == 0 for j in (0,1)) for ds in front)
        continue
    gap = r+1-m
    if gap > 20 or len(front)*3**(gap//2) > 2_000_000 or r > 250:
        print("early sieve stopped before cut", r, "gap", gap, "parents", len(front))
        break
    mid = m+gap//2
    table = defaultdict(list)
    for u,v,ds in sums(w[mid:],p):
        table[u,v].append(ds)
    left = sums(w[m:mid],p)
    nxt = []
    for ds in front:
        u0,v0 = (sum(d*v[j] for d,v in zip(ds,w))%p for j in (0,1))
        for u,v,ls in left:
            for rs in table.get(((-u0-u)%p,(-v0-v)%p), ()):
                child = ds+ls+rs
                if canonical(child) == child:
                    nxt.append(child)
    front = nxt
    print("cut",r,"normalized survivors",len(front))
    assert (0,)*(r+1) in front and (1,)*(r+1) in front
print("last frontier:", len(front[0])-1, "survivors by seed:", sorted(Counter(d[:9] for d in front).items()))
```
