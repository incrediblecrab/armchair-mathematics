```python
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from math import comb
import numpy as np

def mask(labels):
    return sum(1 << (i-1) for i in labels)

A, B = mask(range(1,5)), mask(range(5,10))
p, q = 1 << 12, 1 << 13

def extend(r, U, V):
    X = np.arange(len(r))
    # U is contained in cl(X) iff adjoining all of U preserves rank.
    outside = (r[X | U] != r) & (r[X | V] != r)
    return np.concatenate((r, r + outside))

r0 = np.array([min(7,s.bit_count()) for s in range(p)], dtype=np.int16)
r1 = extend(r0, A, B)
N = 2*q
X = np.arange(N)
bits = [1 << i for i in range(14)]
missing = [X[(X & e) == 0] for e in bits]
squares = [(e,f,X[(X & (e|f)) == 0]) for e,f in combinations(bits,2)]
parity = [(-1)**s.bit_count() for s in range(N)]

def compute(r):
    assert r[0] == 0 and r[-1] == 7
    flat = np.ones(N, dtype=bool)
    for e, s in zip(bits, missing):
        inc = r[s|e] - r[s]
        assert np.all((inc == 0) | (inc == 1))
        flat[s] &= inc == 1
    for e,f,s in squares:
        assert np.all(r[s|e] + r[s|f] >= r[s] + r[s|e|f])
    levels = [X[flat & (r == j)] for j in range(8)]
    assert levels[0].tolist() == [0] and levels[7].tolist() == [N-1]

    # Solve A h = Z[:,top]. Object arrays use unbounded Python integers.
    h = np.zeros((N,8), dtype=object)
    for j,S in enumerate(levels):
        h[S,7-j] = (-1)**(7-j)
    for j in range(7,0,-1):
        m = max(1,7-j)
        T = levels[j]
        assert not h[T,m:].any()
        v = np.zeros((N,m), dtype=object)
        v[T] = h[T,:m]
        for e in bits:
            w = v.reshape(-1,2,e,m)
            w[:,0] += w[:,1]  # v[s] becomes the sum over superflats of rank j
        for k,S in enumerate(levels[:j]):
            gap = j-k
            term = v[S] if gap % 2 else -v[S]
            for i in range(gap+1):
                h[S,i:i+m] += term

    H = tuple(map(int,h[0,:7]))
    assert h[0,7] == 0 and H == H[::-1]
    # Grouping the Boolean Mobius sum by closure gives mu(bottom,top).
    assert H[0] == -sum(parity[s] for s in X[r == 7])
    g = []
    for i in range(4):
        g.append(H[i] - sum(g[k]*comb(6-2*k,i-k) for k in range(i)))
    assert all(H[i] == sum(g[k]*comb(6-2*k,i-k) for k in range(4)
                           if 0 <= i-k <= 6-2*k) for i in range(7))
    return tuple(g), tuple(map(len,levels))

def disc(g):
    a,b,c,d = g
    return b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d

rows = []
for labels in [(10,), (5,10)]:
    J = mask(labels)
    C = A | J | p
    blocks = defaultdict(int)
    for i in range(12):
        e = 1 << i
        blocks[tuple(bool(M & e) for M in (A,B,J))] |= e
    orbits = defaultdict(list)
    for ds in combinations(range(1,13),5):
        D = mask(ds)
        if D & A == A or D & B == B or (A|J|D).bit_count() < 9:
            continue
        key = tuple((D & block).bit_count() for block in blocks.values())
        orbits[key].append(ds)
    print("J, orbits, labelled choices:", labels, len(orbits), sum(map(len,orbits.values())))
    groups = defaultdict(list)
    for choices in orbits.values():
        ds = choices[0]
        g, levels = compute(extend(r1,C,mask(ds)))
        groups[g].append((ds,len(choices),levels))
        rows.append((labels,ds,g,disc(g)))
    for g, cases in groups.items():
        print("orbits, labelled, example D, flats by rank, gamma, discriminant:",
              len(cases), sum(v[1] for v in cases), cases[0][0], cases[0][2], g, disc(g))
    print("orbit counts by intersection:",
          sorted(Counter((mask(ds)&(A|J)).bit_count() for ds,_,_ in
                         (v for cases in groups.values() for v in cases)).items()))

print("min/max discriminant rows:", min(rows,key=lambda z:z[3]), max(rows,key=lambda z:z[3]))
gs = {z[2] for z in rows}
def scaled(g,t):
    return sum(c*t.numerator**i*t.denominator**(3-i) for i,c in enumerate(g))
ts = sorted({Fraction(-a,b) for a in range(1,17) for b in range(1,33)},
            key=lambda t:(abs(t.numerator)+t.denominator,t))
pair = next(((u,v) for u in ts if min(scaled(g,u) for g in gs)>0
             for v in ts if u<v and max(scaled(g,v) for g in gs)<0), None)
if pair:
    u,v = pair
    print("common separators; minima of g3, den(u)^3 G(u), -den(v)^3 G(v), g0:",
          u,v,min(g[3] for g in gs),min(scaled(g,u) for g in gs),
          min(-scaled(g,v) for g in gs),min(g[0] for g in gs))
```
