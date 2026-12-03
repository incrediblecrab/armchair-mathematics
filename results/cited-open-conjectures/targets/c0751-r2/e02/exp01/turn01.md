```python
from collections import Counter, defaultdict
from itertools import combinations
from math import gcd

S8 = [(0,-1),(3,-1),(-4,0),(0,0),(6,0),(-1,1),(2,1),(0,2)]
S10 = S8 + [(-2,0),(4,0)]
S14 = [(-5,-5),(5,-5),(-1,-2),(1,-2),(-2,-1),(-1,-1),(2,-1),
       (-2,1),(-1,1),(2,1),(-1,2),(1,2),(-5,5),(5,5)]
S16 = S14 + [(-3,-3),(3,3)]
S18 = S16 + [(-3,3),(3,-3)]
I47 = sorted({i*i % 47 for i in range(47)})  # origin index plus nonzero squares

# For Paley, clear each real chord ratio using complex chord differences
# in Z[zeta_47]. A nonzero minor under zeta_47 -> 64 in F_283 certifies
# a nonzero minor before specialization, hence also for the real equations.
P = 283
assert 64 != 1 and pow(64, 47, P) == 1

def det_mod(rows):
    a = [r[:] for r in rows]
    det = 1
    for j in range(len(a)):
        k = next((k for k in range(j, len(a)) if a[k][j] % P), None)
        if k is None:
            return 0
        if k != j:
            a[j], a[k] = a[k], a[j]
            det = -det
        v = a[j][j] % P
        det = det * v % P
        inv = pow(v, -1, P)
        for k in range(j+1, len(a)):
            t = a[k][j] * inv % P
            if t:
                a[k] = [(x-t*y) % P for x,y in zip(a[k],a[j])]
    return det % P

def test(name, A, cyclo=False):
    n = len(A)
    groups = defaultdict(list)
    for i,j in combinations(range(n), 2):
        if cyclo:
            key = (A[i]+A[j]) % 47
            scale = (pow(64,A[j],P)-pow(64,A[i],P)) % P
        else:
            dx,dy = (b-a for a,b in zip(A[i],A[j]))
            g = gcd(dx,dy)
            if (dx or dy) < 0:
                g = -g
            key = (dx//g,dy//g)
            scale = dx or dy
        assert scale % P
        groups[key].append((i,j,scale))

    # The first three points are noncollinear in each input. Pin their
    # heights to zero by subtracting an affine function.
    if not cyclo:
        (x,y),(v,w),(s,t) = A[:3]
        assert (v-x)*(t-y) != (s-x)*(w-y)
    rows, hist = [], Counter()
    for block in groups.values():
        parent = list(range(n))
        def root(i):
            while i != parent[i]:
                i = parent[i]
            return i
        for i,j,_ in block:
            parent[root(i)] = root(j)
        hist[len({root(i) for i in range(n)})] += 1

        # Comparing each chord to the first in its block is equivalent
        # to comparing every pair. Add coefficients even for shared endpoints.
        a,b,v = block[0]
        for i,j,w in block[1:]:
            r = [0]*n
            r[j] += v
            r[i] -= v
            r[b] -= w
            r[a] += w
            rows.append([x % P for x in r[3:]])

    # det(M^T M) != 0 gives a compact full-column-rank certificate.
    cols = list(zip(*rows))
    gram = [[sum(x*y for x,y in zip(c,d)) % P for d in cols] for c in cols]
    gram_det = det_mod(gram)
    print(name, "n", n, "secant-line-count histogram", sorted(hist.items()),
          "pinned matrix", (len(rows),n-3), "Gram det mod 283", gram_det)
    if gram_det:
        print("  exact rank", n-3, "quotient dimension 0")
        return

    # A Gram determinant can vanish in finite characteristic even at full
    # column rank. In that case select independent original rows directly.
    basis, chosen = {}, []
    for k,row in enumerate(rows):
        r = row[:]
        for j in sorted(basis):
            t = r[j]
            if t:
                r = [(x-t*y) % P for x,y in zip(r,basis[j])]
        j = next((i for i,x in enumerate(r) if x), None)
        if j is not None:
            inv = pow(r[j],-1,P)
            basis[j] = [x*inv % P for x in r]
            chosen.append(k)
    if len(chosen) == n-3:
        print("  exact rank", n-3, "quotient dimension 0; minor rows", chosen,
              "det mod 283", det_mod([rows[k] for k in chosen]))
    else:
        print("  exact rank lower bound only:", len(chosen))

for A in (S8,S10,S14,S16,S18):
    test("S"+str(len(A)), A)
print("Paley indices:", I47)
test("Paley47", I47, True)
```
