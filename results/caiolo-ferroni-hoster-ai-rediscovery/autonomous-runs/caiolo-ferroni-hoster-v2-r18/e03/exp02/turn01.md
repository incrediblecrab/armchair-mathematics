```python
from itertools import combinations, permutations, product
from math import comb, prod

edges = list(combinations(range(4), 2))  # 01, 02, 03, 12, 13, 23
parts = [p for p in product(range(4), repeat=4)
         if p[0] == 0 and all(p[i] <= 1 + max(p[:i]) for i in range(1, 4))]
assert len(parts) == 15
cuts = [(2*(4-len(set(p))), [i for i, (a,b) in enumerate(edges) if p[a] != p[b]])
        for p in parts]
rank = {k: min(c + sum(k[i] for i in cut) for c, cut in cuts)
        for k in product(range(3), repeat=6)}
flats = sorted((k for k in rank if all(
    rank[k[:i] + (k[i]+1,) + k[i+1:]] > rank[k] for i in range(6) if k[i] < 2)),
    key=lambda k: (rank[k], k))
print("Flat types by rank:", [sum(rank[k] == r for k in flats) for r in range(7)])

# The mask records coordinates where a lower singleton is chosen inside a full class.
lower = []
for k in flats:
    lower.append([(j, rank[k]-rank[h], sum(1 << i for i in range(6) if h[i] == 1 and k[i] == 2))
                  for j,h in enumerate(flats) if rank[h] < rank[k] and all(a <= b for a,b in zip(h,k))])

def monomials(m):
    return [prod(m[i] for i in range(6) if s >> i & 1) for s in range(64)]

def invert(m):
    mult = monomials(m)
    F = [[1]]
    for k, row in zip(flats[1:], lower[1:]):
        p = [0]*(rank[k]+1)
        for j,d,s in row:
            w = (-1)**(d+1) * mult[s]
            for a,v in enumerate(F[j]):
                for b in range(d+1):
                    p[a+b] += w*v
        F.append(p)
    H = F[-1].copy()
    for j,d,s in lower[-1]:
        for a,v in enumerate(F[j]):
            H[a+d] += (-1)**d * mult[s] * v
    A = H[0]
    B = H[1]-5*A
    C = H[2]-10*A-3*B
    assert H == [A, 5*A+B, 10*A+3*B+C, 10*A+3*B+C, 5*A+B, A, 0]
    return A,B,C

images = [tuple(edges.index(tuple(sorted((p[a], p[b])))) for a,b in edges)
          for p in permutations(range(4))]
rep = [min(sum(1 << im[i] for i in range(6) if s >> i & 1) for im in images)
       for s in range(64)]
corners = {s: invert(tuple(2+((s >> i) & 1) for i in range(6))) for s in sorted(set(rep))}
assert len(corners) == 11
coef = [corners[rep[s]] for s in range(64)]
for i in range(6):
    for s in range(64):
        if s >> i & 1:
            coef[s] = tuple(a-b for a,b in zip(coef[s], coef[s ^ (1 << i)]))
print("Shifted gamma coefficients: representative edge subset, orbit size, (A,B,C)")
for s in corners:
    print(",".join(f"{a}{b}" for i,(a,b) in enumerate(edges) if s >> i & 1) or "empty",
          rep.count(s), coef[s])

def evaluate(m):
    w = monomials(tuple(v-2 for v in m))
    return tuple(sum(w[s]*coef[s][j] for s in range(64)) for j in range(3))

test = (2,3,8,64,5,11)
assert evaluate(test) == invert(test)
trit = [sum(3**i for i in range(6) if s >> i & 1) for s in range(64)]
D = [0]*729
for s,(a,b,c) in enumerate(coef):
    for z,(aa,bb,cc) in enumerate(coef):
        D[trit[s]+trit[z]] += b*bb-4*a*cc
print("D constant, positive/zero/negative counts:", D[0],
      sum(v > 0 for v in D), D.count(0), sum(v < 0 for v in D))
for degree in range(13):
    vals = [v for k,v in enumerate(D) if sum((k//3**i)%3 for i in range(6)) == degree]
    print("D degree, min, max:", degree, min(vals), max(vals))
print("k with coefficient certificate G(-1/k)<0:",
      [k for k in range(1,41) if all(k*k*a-k*b+c <= 0 for a,b,c in coef)
       and k*k*coef[0][0]-k*coef[0][1]+coef[0][2] < 0])

if min(D) < 0:
    best = None
    for m in product((2,3,8,64), repeat=6):
        a,b,c = evaluate(m)
        item = (b*b-4*a*c, m, (a,b,c))
        if best is None or item < best:
            best = item
    assert invert(best[1]) == best[2]
    print("Grid minimum (D, weights, gamma):", best)

# Independent anchor: no partition rank formula, occupancy compression, or T inversion.
# Enumerate labeled forests, take their disjoint unions, and count EL descent sets.
ends = [e for e in edges for _ in range(2)]
N = 1 << len(ends)
forests = []
for s in range(N):
    if s.bit_count() > 3:
        continue
    parent = list(range(4))
    def root(a):
        while parent[a] != a:
            a = parent[a]
        return a
    for i,(a,b) in enumerate(ends):
        if s >> i & 1:
            a,b = root(a),root(b)
            if a == b:
                break
            parent[a] = b
    else:
        forests.append(s)
r = [-1]*N
for a in forests:
    for b in forests:
        if not (a & b):
            r[a|b] = (a|b).bit_count()
bits = [1 << i for i in range(len(ends))]
for bit in bits:
    for s in range(N):
        if s & bit:
            r[s] = max(r[s], r[s ^ bit])
cl = [sum(bit for bit in bits if r[s|bit] == r[s]) for s in range(N)]
covers = {s: {cl[s|bit] for bit in bits if not s & bit} for s in range(N) if cl[s] == s}
assert r[-1] == 6
h = [0]*32
def walk(s, prev, desc):
    if s == N-1:
        h[desc] += 1
        return
    for v in covers[s]:
        new = v ^ s
        label = new & -new
        walk(v, label, desc | ((1 << (r[s]-1)) if prev > label else 0))
walk(0,0,0)
stable = sorted((s for s in range(16) if not (s & (s << 1))), key=lambda s:(s.bit_count(),s))
gamma = tuple(sum(h[31 ^ s] for s in stable if s.bit_count() == j) for j in range(3))
assert gamma == coef[0]
print("All-two labeled flats by rank:", [sum(r[s] == j for s in covers) for j in range(7)])
print("All-two EL counts (omitted ranks, h):",
      [(tuple(i+1 for i in range(4) if s >> i & 1), h[31 ^ s]) for s in stable])
print("All-two maximal chains, gamma, D:", sum(h), gamma, D[0])
```
