```python
from collections import Counter
from itertools import combinations
from time import monotonic

def test(q, B, pencils):
    n = q*q + q + 1
    L = [sum(1 << ((b+i) % n) for b in B) for i in range(n)]
    assert all((a & b).bit_count() == 1 for a, b in combinations(L, 2))
    I = [i for i in range(n) if not pencils or L[i] & 0b111]
    m = len(I)
    assert m == (3*q if pencils else n)
    canonical = 1 << (n-len(B))

    # Initially w[t] counts sets containing every line named by t.
    union = [0] * (1 << m)
    for t in range(1, 1 << m):
        b = t & -t
        union[t] = union[t ^ b] | L[I[b.bit_length()-1]]
    w = [1 << (n-u.bit_count()) for u in union]
    for j in range(m):
        b = 1 << j
        for start in range(0, 1 << m, 2*b):
            for t in range(start, start+b):
                w[t] -= w[t+b]
    assert min(w) >= 0 and sum(w) == 1 << n
    assert all(sum(w[t] for t in range(1 << m) if t >> j & 1) == canonical
               for j in range(m))
    if q == 3:
        direct = Counter(sum(1 << j for j, i in enumerate(I) if S & L[i] == L[i])
                         for S in range(1 << n))
        assert all(w[t] == direct[t] for t in range(1 << m))

    V = sorted((t for t in range(1, 1 << m) if w[t]),
               key=lambda t: (t.bit_count(), t))
    hist = Counter()
    for t in V:
        hist[t.bit_count()] += w[t]
    print("q, B, allowed translates:", q, B, I, flush=True)
    print("canonical, nonempty signature count, weight by signature size:",
          canonical, len(V), sorted(hist.items()), flush=True)

    # A singleton forces its canonical family. Otherwise pin the first
    # signature in V used by the clique. Disjoint-label bins give integer
    # upper bounds: a clique takes at most the heaviest signature in each bin.
    nodes = 0
    roots = 0
    deadline = monotonic() + 70
    def search(C, chosen, value):
        nonlocal nodes
        nodes += 1
        if nodes % 100 == 0 and monotonic() > deadline:
            raise TimeoutError
        if value > canonical:
            return chosen
        if value + sum(w[t] for t in C) <= canonical:
            return None
        bins = []
        cap = value
        for t in C:  # decreasing weight
            for j, u in enumerate(bins):
                if not t & u:
                    bins[j] |= t
                    break
            else:
                bins.append(t)
                cap += w[t]
                if cap > canonical:
                    break
        if cap <= canonical:
            return None
        a, *rest = C
        found = search([t for t in rest if a & t], chosen+[a], value+w[a])
        return found if found is not None else search(rest, chosen, value)

    try:
        for i, t in enumerate(V):
            if t.bit_count() < 2:
                continue
            if sum(v for k, v in hist.items() if k >= t.bit_count()) <= canonical:
                break
            roots += 1
            C = sorted((s for s in V[i+1:] if s & t), key=w.__getitem__, reverse=True)
            found = search(C, [t], w[t])
            if found:
                assert all(a & b for a, b in combinations(found, 2))
                labels = [[I[j] for j in range(m) if a >> j & 1] for a in found]
                print("COUNTEREXAMPLE: take every point set with one of these exact signatures:",
                      labels, "total size:", sum(w[a] for a in found), flush=True)
                return True
    except TimeoutError:
        print("UNRESOLVED; roots visited, search nodes:", roots, nodes, flush=True)
        return False
    print("CERTIFIED maximum:", canonical, "density: 1/"+str(1 << len(B)),
          "roots tested:", roots, "search nodes:", nodes, flush=True)
    return False

for args in [(3, (0,1,3,9), False), (3, (0,1,3,9), True),
             (4, (0,1,4,14,16), True)]:
    if test(*args):
        break
```
