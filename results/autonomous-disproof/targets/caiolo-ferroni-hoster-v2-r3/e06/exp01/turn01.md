```python
from fractions import Fraction
from itertools import combinations
from math import comb
import numpy as np
import sympy as sp

# Bits 0..5: rim i--(i+1); bits 6..11: spoke hub--i; bit 12: new point.
edges = [(i, (i+1) % 6) for i in range(6)] + [(6, i) for i in range(6)]
e = 1 << 12

def graphic(x):
    p = list(range(7))
    def root(i):
        while p[i] != i:
            i = p[i]
        return i
    for j, (a, b) in enumerate(edges):
        if x >> j & 1:
            p[root(a)] = root(b)
    cc = [root(i) for i in range(7)]
    cl = sum(1 << j for j, (a, b) in enumerate(edges) if cc[a] == cc[b])
    # Full incidence representation: v has hub coordinate zero.
    balance = [0]*7
    for i in range(6):
        balance[cc[i]] += (-1)**i
    return 7-len(set(cc)), cl, not any(balance)

data = [graphic(x) for x in range(e)]
R = [z[0] for z in data]
CL = [z[1] for z in data]
F = sorted(set(CL))
levels = [[f for f in F if R[f] == i] for i in range(7)]
rep = frozenset(f for f in F if data[f][2])
assert all(data[x][2] == (CL[x] in rep) for x in range(e))
print("wheel flat counts:", list(map(len, levels)), flush=True)

up = {f: {g for g in F if f & g == f} for f in F}
down = {f: {g for g in F if f & g == g and f != g} for f in F}
rules = {f: [] for f in F}
for a, b in combinations(F, 2):
    m = a & b
    if m not in (a, b) and R[a]+R[b] == R[m]+R[a|b]:
        rules[a].append((b, m))
        rules[b].append((a, m))

def least_cut(a, b):
    C = up[a] | up[b]
    queue = list(C)
    while queue:
        f = queue.pop()
        for g, m in rules[f]:
            if g in C and m not in C:
                new = up[m] - C
                C.update(new)
                queue.extend(new)
    return frozenset(C)

actions = []
for k in range(6):
    for d in (1, -1):
        perm = [(k+d*i-(d == -1)) % 6 for i in range(6)]
        perm += [6+(k+d*i) % 6 for i in range(6)]
        actions.append({f: sum(1 << perm[i] for i in range(12) if f >> i & 1)
                        for f in F})

def minima(C):
    return tuple(sorted(f for f in C if down[f].isdisjoint(C)))

def cut_key(C):
    m = minima(C)
    return min(tuple(sorted(p[f] for f in m)) for p in actions)

alt = (21, 42)
altcut = least_cut(*alt)
altkey = cut_key(altcut)
assert altcut <= rep and 0 not in rep
print("alternating: least/represented sizes, equal, respective minima:",
      len(altcut), len(rep), altcut == rep, minima(altcut), minima(rep), flush=True)

def cases(i, j):
    orbits = set()
    raw = 0
    for a in levels[i]:
        for b in levels[j]:
            if (i == j and a >= b) or a & b or R[a|b] != 5:
                continue
            raw += 1
            images = [(p[a], p[b]) for p in actions]
            if i == j:
                images = [tuple(sorted(pair)) for pair in images]
            orbits.add(min(images))
    classes = {}
    principal = 0
    for a, b in sorted(orbits):
        C = least_cut(a, b)
        key = cut_key(C)
        if len(key) == 1:
            principal += 1
        else:
            classes.setdefault(key, ((a, b), C))
    keys = sorted(classes, key=lambda key: classes[key][0])
    if len(keys) <= 32:
        chosen = keys
    else:
        chosen = [altkey] if i == j else []
        pool = [k for k in keys if k not in chosen]
        n = 32-len(chosen)
        chosen += [pool[h*(len(pool)-1)//(n-1)] for h in range(n)]
    print((i,j), "raw pairs, pair orbits, principal pair orbits, nonprincipal cut orbits, tested:",
          raw, len(orbits), principal, len(keys), len(chosen), flush=True)
    return [classes[k] for k in chosen]

r0 = np.array(R, dtype=np.int64)
cl0 = np.array(CL, dtype=np.int64)
masks = np.arange(2*e, dtype=np.int64)

def extension(C):
    member = np.zeros(e, dtype=np.int64)
    member[list(C)] = 1
    r = np.concatenate((r0, r0 + 1 - member[cl0]))
    flat = np.ones(2*e, dtype=bool)
    for i in range(13):
        b = 1 << i
        flat &= ((masks & b) != 0) | (r[masks | b] > r)
    return [masks[flat & (r == i)] for i in range(7)]

def gamma(L):
    # f[S] counts chains whose internal ranks are exactly S.
    # All f[S] <= # maximal chains <= 13*12*11*10*9*8 (least-new labels).
    Z = {(i,j): ((L[j][:,None] & L[i][None,:]) == L[i]).astype(np.int64)
         for j in range(2,6) for i in range(1,j)}
    vec, f = {}, [1]
    for s in range(1,32):
        j = s.bit_length()
        u = s ^ (1 << (j-1))
        vec[s] = (Z[u.bit_length(),j] @ vec[u] if u
                  else np.ones(len(L[j]), dtype=np.int64))
        f.append(int(vec[s].sum()))
    h = f.copy()
    for i in range(5):
        for s in range(32):
            if s & (1 << i):
                h[s] -= h[s ^ (1 << i)]
    assert min(h) >= 0
    g = [0,0,0]
    for s in range(16):
        if not (s & (s << 1)):
            g[s.bit_count()] += h[31 ^ s]
    return tuple(g)

def chow(g):
    return tuple(sum(a*comb(5-2*i, j-i) for i,a in enumerate(g) if i <= j <= 5-i)
                 for j in range(6))

def direct(L):
    # Strict-interval recurrence from Definitions 2.4, 2.8 and 3.1.
    flats = [int(f) for lev in L for f in lev]
    rank = {int(f): i for i,lev in enumerate(L) for f in lev}
    assert flats[0] == 0 and flats[-1] == 2*e-1
    H = {flats[-1]: [1]}
    for s in reversed(flats[:-1]):
        rs = rank[s]
        mu = {s: 1}
        h = [0]*(6-rs)
        for u in flats:
            if u == s or s & u != s:
                continue
            k = rank[u]-rs
            coeff = [0]*k
            for w, v in mu.items():
                if w & u == w:
                    coeff[rank[w]-rs] += v
            mu[u] = -sum(coeff)
            prefix = 0
            for j, a in enumerate(coeff):
                prefix += a
                quotient = -((-1)**k)*prefix
                for l, b in enumerate(H[u]):
                    h[j+l] += quotient*b
        H[s] = h
    return tuple(H[0])

def evaluate(pair, C):
    g = gamma(extension(C))
    a,b,c = g
    D = b*b-4*a*c
    ratio = Fraction(b*b,4*a*c) if a*c else None
    return (pair,C,g,D,ratio)

def summary(row):
    pair,C,g,D,ratio = row
    return dict(pair=pair, cut_size=len(C), cut_minima=minima(C), gamma=g,
                discriminant=D, ratio=str(ratio))

allrows = []
verify = []
for pat in [(3,3),(2,4)]:
    rows = [evaluate(pair,C) for pair,C in cases(*pat)]
    allrows.extend(rows)
    finite = sorted((row for row in rows if row[-1] is not None), key=lambda row: row[-1])
    print(pat, "positive quadratic count, distinct gamma, D<0, D=0:",
          len(finite),len({row[2] for row in rows}),
          sum(row[3]<0 for row in rows),sum(row[3]==0 for row in rows))
    if finite:
        print(pat, "MIN", summary(finite[0]), "MAX ratio", finite[-1][-1], flush=True)
        verify.append(finite[0])
    verify.extend(row for row in rows if row[3]<0)

for name,C in [("alternating least",altcut),("alternating represented",rep)]:
    row = evaluate(alt,C)
    allrows.append(row)
    verify.append(row)
    print(name, summary(row), flush=True)

print("distinct tested marked cut orbits:", len({cut_key(z[1]) for z in allrows}))
for q in range(1,129):
    vals = [q*q*a-q*b+c for _,_,(a,b,c),_,_ in allrows]
    if max(vals)<0:
        print("common separator -1/q: q, min and max of q^2 G(-1/q):", q,min(vals),max(vals))
        break

x = sp.symbols("x")
seen = set()
for pair,C,g,D,ratio in verify:
    if C in seen:
        continue
    seen.add(C)
    L = extension(C)
    H = direct(L)
    assert H == chow(g), (pair,g,H,chow(g))
    poly = sp.Poly.from_list(list(reversed(H)), gens=x).sqf_part()
    print("DEFINITION CHECK", pair, "flat counts", list(map(len,L)), "H ascending", H,
          "squarefree degree / negative roots", poly.degree(), poly.count_roots(-sp.oo,0),
          flush=True)
```
