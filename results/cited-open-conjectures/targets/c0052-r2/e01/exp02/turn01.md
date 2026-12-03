```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import comb, gcd

def D(F):
    G = Counter()
    for (x, y, z), w in F.items():
        if x: G[x-1, y+1, z+1] += x*w
        if y: G[x+1, y-1, z+1] += y*w
        if z: G[x+1, y+1, z-1] += z*w
    return G

@cache
def enumerator(parts):
    if not parts:
        return {(1, 0, 0): 1}
    F = enumerator(parts[:-1])
    v = 1 + sum(parts[:-1])
    if parts[-1] == 1:
        G = D(F)
        assert sum(G.values()) == v * sum(F.values())
    else:
        assert parts[-1] == 2
        G = D(D(F))
        for (x, y, z), w in F.items():
            G[x+2, y, z] += (y+z)*w
            G[x, y+2, z] += (x+z)*w
            G[x, y, z+2] += (x+y)*w
        assert all(w % 2 == 0 for w in G.values())
        G = {k: w//2 for k, w in G.items() if w}
        assert 2*sum(G.values()) == v*(v+3)*sum(F.values())
    return G

def rows(parts):
    R = defaultdict(Counter)
    for (x, y, z), w in enumerator(parts).items():
        R[x//2][y//2] += w
    return {i: tuple(row[j] for j in range(max(row)+1)) for i, row in R.items()}

# Independent small-size check: merge labels in every distinct-label tree.
# The preorder sequence of (label, outdegree) identifies the resulting plane tree.
def direct(parts):
    labels = [0] + [j for j, p in enumerate(parts, 1) for _ in range(p)]
    n = len(labels)-1
    seen, F = set(), Counter()
    for parents in product(*(range(j) for j in range(1, n+1))):
        kids = [[] for _ in labels]
        dep = [0]*len(labels)
        for j, p in enumerate(parents, 1):
            kids[p].append(j)
            dep[j] = dep[p]+1
        key, stack = [], [0]
        while stack:
            j = stack.pop()
            key.append((labels[j], len(kids[j])))
            stack.extend(reversed(kids[j]))
        key = tuple(key)
        if key not in seen:
            seen.add(key)
            x = sum(len(k)%2 == 0 and d%2 == 0 for k, d in zip(kids, dep))
            y = sum(len(k)%2 == 0 and d%2 == 1 for k, d in zip(kids, dep))
            F[x, y, n+1-x-y] += 1
    return F

def primitive(P):
    P = list(P)
    while P and not P[-1]:
        P.pop()
    g = gcd(*P)
    return tuple(c//g for c in P)

def negrem(A, B):
    # Positive scaling at every elimination preserves Sturm signs.
    while A and len(A) >= len(B):
        shift = len(A)-len(B)
        g = gcd(A[-1], B[-1])
        m = abs(B[-1])//g
        n = (A[-1]//g) * (1 if B[-1] > 0 else -1)
        R = [m*c for c in A]
        for j, b in enumerate(B):
            R[shift+j] -= n*b
        A = primitive(R)
    return tuple(-c for c in A)

@cache
def sturm(P):
    # (real roots with multiplicity, distinct real roots, V(-inf), V(+inf), deg gcd)
    if len(P) == 1:
        return (0, 0, 0, 0, 0)
    S = [P, primitive(j*P[j] for j in range(1, len(P)))]
    while len(S[-1]) > 1:
        R = negrem(S[-2], S[-1])
        if not R:
            break
        S.append(R)
    def variations(left):
        signs = [(q[-1] > 0) ^ (left and (len(q)-1)%2 == 1) for q in S]
        return sum(a != b for a, b in zip(signs, signs[1:]))
    vm, vp = variations(True), variations(False)
    distinct = vm-vp
    gdeg = len(S[-1])-1
    assert 0 <= distinct <= len(P)-1-gdeg
    real = distinct + (sturm(S[-1])[0] if gdeg else 0)
    return real, distinct, vm, vp, gdeg

def compositions(a, b, c):
    A, B, C = (1,)*a, (1,)*b, (1,)*c
    return (A+(2,)+B+(2,)+C, A+(1,1)+B+(2,)+C, A+(2,)+B+(1,1)+C)

for p in compositions(2, 1, 0):
    F = direct(p)
    assert F == enumerator(p)
    print("direct tree check:", p, "trees:", sum(F.values()))
print("smallest case rows (i, ascending coefficients, Sturm tuple):",
      [(i, P, sturm(primitive(P))) for i, P in sorted(rows(compositions(2,1,0)[0]).items())])

ncases = nrows = repeated = nfail = isolated = 0
degree_hist = Counter()
examples = {}
for s in range(3, 19):
    for a in range(2, s):
        for b in range(1, s-a+1):
            c = s-a-b
            p, split1, split2 = compositions(a, b, c)
            ncases += 1
            for i, P in sorted(rows(p).items()):
                nrows += 1
                d = len(P)-1
                degree_hist[d] += 1
                cert = sturm(primitive(P))
                repeated += cert[4] > 0
                if cert[0] < d:
                    nfail += 1
                    controls = []
                    for q in (split1, split2):
                        Q = rows(q)[i]
                        controls.append((q, Q, sturm(primitive(Q))))
                    clean = all(k[0] == len(Q)-1 for _, Q, k in controls)
                    isolated += clean
                    examples.setdefault(clean, ((a,b,c), i, P, cert, controls))
assert ncases == comb(18, 3)
print("compositions:", ncases, "nonzero rows:", nrows, "rows by degree:", sorted(degree_hist.items()))
print("rows with multiple roots:", repeated, "rows with nonreal roots:", nfail,
      "failures real-rooted in both controls:", isolated)
for clean, ex in examples.items():
    print("first failure, both controls real-rooted =", clean, ":", ex)
```
