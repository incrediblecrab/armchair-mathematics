```python
from itertools import combinations, permutations
from math import gcd
from time import monotonic
from pysat.solvers import Minisat22

S = (4, -4, 6, -6)

def patterns(p):
    a = bytearray([255])*p
    def fill():
        i = a.find(b'\xff')
        if i < 0:
            yield bytes(a)
            return
        for t, s in enumerate(S):
            j = (i+s) % p
            if j != i and a[j] == 255:
                a[i], a[j] = t, t^1
                yield from fill()
                a[i] = a[j] = 255
    return fill()

def orbit(a):
    # Reflection i -> -i reverses the order and negates displacements.
    b = bytes(t^1 for t in reversed(a))
    return {w[j:]+w[:j] for w in (a,b) for j in range(len(a))}

def colour(d, n, k):
    p = len(d)
    row = [tuple(k*i+j+1 for j in range(k)) for i in range(n)]
    adj = [((i-1)%n, (i+1)%n, (i+d[i%p])%n) for i in range(n)]
    f = [[row[0][0]], [row[1][1]]]
    distinct = list(permutations(range(k), 3)) if k == 4 else ()
    for i, (l,r,m) in enumerate(adj):
        x = row[i]
        f.append(x)
        f.extend((-a,-b) for a,b in combinations(x,2))
        for j in (r,m) if i < m else (r,):
            f.extend((-a,-b) for a,b in zip(x,row[j]))
        # Exclude monochromatic triples. For k=3 properness already
        # excludes rainbow triples; for k=4 exclude them explicitly.
        A,B,C = row[l], row[r], row[m]
        f.extend((-a,-b,-c) for a,b,c in zip(A,B,C))
        f.extend((-A[a],-B[b],-C[c]) for a,b,c in distinct)
    with Minisat22(bootstrap_with=f) as solver:
        if not solver.solve():
            return None
        pos = set(x for x in solver.get_model() if x > 0)
    w = tuple(next(j for j,x in enumerate(v) if x in pos) for v in row)
    for i, ns in enumerate(adj):
        z = {w[j] for j in ns}
        assert len(z) == 2 and w[i] not in z
    return ''.join(map(str,w))

def search():
    start = monotonic()
    for p in range(4, 45, 4):
        r = 20//gcd(p,20)
        n = r*p
        seen = set()
        counts = [0,0]
        example = None
        for a in patterns(p):
            if a in seen or (a+a).find(a,1) != p:
                continue
            seen.update(orbit(a))
            d = tuple(S[t] for t in a)
            assert all(d[(i+s)%p] == -s for i,s in enumerate(d))
            if colour(d,n,3) is not None:
                counts[0] += 1
            else:
                w = colour(d,n,4)
                if w is None:
                    print('CANDIDATE', dict(d=d,r=r,n=n), flush=True)
                    return
                counts[1] += 1
                if example is None:
                    example = (d,w)
            if monotonic()-start > 225:
                print('partial', dict(p=p,r=r,chi3_chi4=counts,first4=example), flush=True)
                return
        print('complete', dict(p=p,r=r,primitive_labelled=len(seen),
              chi3_chi4_orbits=counts,first4=example), flush=True)

# The least admissible r suffices for ruling out every repeat of a
# matching: any colouring found here tiles every admissible larger N.
search()
```
