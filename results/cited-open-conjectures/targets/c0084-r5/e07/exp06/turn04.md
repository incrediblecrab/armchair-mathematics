```python
from collections import Counter
from functools import lru_cache, reduce
from itertools import permutations
from math import gcd
import numpy as np

def shuffled_stars(J, C, P, Q, movable, min_second):
    S = J + C
    m, n = len(J), len(S)
    zero = (0,) * n
    adj = [tuple(j for j in range(n) if (i < m) != (j < m)) for i in range(n)]

    def step(v, i, pairing):
        z = pairing + sum(v[j] for j in adj[i]) - v[i]
        return v[:i] + (z,) + v[i+1:]

    @lru_cache(maxsize=120000)
    def rise(v, i):
        d = step(v, i, 1)
        return d if d[i] > v[i] else v

    @lru_cache(maxsize=60000)
    def finish(v):
        suffix = ""
        for i in range(m):
            d = rise(v, i)
            if d != v:
                v, suffix = d, suffix + S[i]
        return v, suffix

    cap = zero
    for s in C:
        cap = rise(cap, S.index(s))

    # Each grid cell contains precisely the distinct Demazure products
    # of order-preserving interleavings of the two indicated prefixes.
    tops, reps = {}, {}
    for perm in permutations(movable):
        V = Q.translate(str.maketrans(movable, "".join(perm)))
        prev = []
        for i in range(len(P)+1):
            row = []
            for j in range(len(V)+1):
                cell = {} if i or j else {cap: C}
                for source, s in ([(prev[j], P[i-1])] if i else []) + (
                                  [(row[-1], V[j-1])] if j else []):
                    k = S.index(s)
                    for c, word in source.items():
                        d = rise(c, k)
                        cell.setdefault(d, word+s if d != c else word)
                row.append(cell)
                if i >= 5 and j >= min_second:
                    for c, word in cell.items():
                        t, suffix = finish(c)
                        if t not in tops:
                            key = tuple(sorted(t[:m])) + tuple(sorted(t[m:]))
                            tops[t] = key
                            reps.setdefault(key, word+suffix)
            prev = row
    print(J, C, "shuffle tops", len(tops), "automorphism classes", len(reps), flush=True)

    # At x=w0(J), d_w(x)=d_w(e) by right W_J symmetry. Short
    # reflections below w give a certified lower bound, even if they
    # do not exhaust the degree. Compare by greedy right descents.
    units = {tuple(int(i == k) for i in range(n)) for k in range(n)}
    roots, layer = set(units), units
    for _ in range(5):
        layer = {d for b in layer for i in range(n)
                 if (d := step(b, i, 0))[i] > b[i]} - roots
        roots.update(layer)
    points = [tuple(sum(b)*u for u in b) for b in sorted(roots)]
    states = [zero] + points
    ids = {c:i for i,c in enumerate(states)}
    assert len(ids) == len(states)
    transitions = []
    for c in states:
        row = []
        for i in range(n):
            d = step(c, i, 1)
            if d[i] >= c[i]:
                d = c
            if d not in ids:
                ids[d] = len(states)
                states.append(d)
            row.append(ids[d])
        transitions.append(row)
    T = np.array(transitions, dtype=np.int32).T.copy()
    start = np.arange(1, len(points)+1, dtype=np.int32)

    def lower_bound(word):
        u = start
        for s in reversed(word):
            u = T[S.index(s), u]
        return int(np.count_nonzero(u == 0))

    @lru_cache(maxsize=70000)
    def real(b):
        if sum(b) == 1:
            return True
        p = [2*b[i]-sum(b[j] for j in adj[i]) for i in range(n)]
        if sum(v*k for v,k in zip(b,p)) != 2:
            return False
        i = next((i for i in range(n) if p[i] > 0), None)
        return i is not None and b[i] >= p[i] and real(b[:i]+(b[i]-p[i],)+b[i+1:])

    @lru_cache(maxsize=90000)
    def quotient_edge(c):
        k = reduce(gcd, c, 0)
        return bool(k and k*k == sum(c[m:]) and real(tuple(v//k for v in c)))

    @lru_cache(maxsize=150000)
    def shift(c, i):
        return step(c, i, int(i >= m))

    def exact_base(red):
        pts = {zero}
        for s in reversed(red):
            i = S.index(s)
            pts |= {shift(c,i) for c in pts}
        return m+sum(map(quotient_edge, pts)), len(pts)

    def verify_zero(red, ncos):
        L = len(red)
        pts, ids, words, parents = [zero], {zero:0}, [""], [None]
        for s in red:
            i = S.index(s)
            for p in range(len(pts)):
                d = step(pts[p], i, 1)
                if d not in ids:
                    assert d[i] > pts[p][i]
                    ids[d] = len(pts)
                    pts.append(d)
                    words.append(words[p]+s)
                    parents.append((p,i))
        assert len(pts) == ncos*(1 << m)
        x = ids[finish(zero)[0]]
        R = [[ids.get(step(c,i,1), -1) for c in pts] for i in range(n)]
        down, degrees, up = [()], [len(s) for s in words], []
        for h,(p,i) in enumerate(parents[1:], 1):
            ds = (p,) + tuple(R[i][k] for k in down[p])
            assert -1 not in ds and len(set(ds)) == len(ds) == len(words[h])
            down.append(ds)
            for k in ds:
                degrees[k] += 1
            if x in ds:
                up.append(h)
        assert degrees[x] == degrees[0] == min(degrees) == L
        assert all(min(R[i]) >= 0 for i in range(m))
        above = [h for h,s in enumerate(words) if all(j in s for j in J)]
        pos = [h for h in above if degrees[h] > L]
        elig = [h for h in up if all(len(words[R[i][h]]) < len(words[h]) for i in range(m))]
        surv = [h for h in elig if degrees[h] > L]
        z = min(pos, key=lambda h:(len(words[h]),words[h]), default=None)
        if z is not None:
            for h in {x,z,*elig}:
                c = pts[h]
                pair = [1-2*c[i]+sum(c[j] for j in adj[i]) for i in range(n)]
                d = 0
                for v in pts:
                    delta = tuple(t-u for t,u in zip(v,c))
                    k = reduce(gcd,delta,0)
                    if not k or min(delta) < 0 < max(delta):
                        continue
                    if min(delta) < 0:
                        k = -k
                    b = tuple(t//k for t in delta)
                    d += real(b) and sum(t*u for t,u in zip(b,pair)) == k
                assert d == degrees[h]
        return dict(red=red,L=L,N=len(pts),above=len(above),positive_above=len(pos),
                    witness=None if z is None else (words[z],degrees[z]),
                    up=len(up),positive_up=sum(degrees[h]>L for h in up),
                    eligible=[(words[h],degrees[h]) for h in elig],survivors=len(surv))

    freq = Counter(tops.values())
    counts, zeros, decisive = Counter(), [], []
    for key, red in reps.items():
        L = len(red)
        lo = lower_bound(red)
        if lo > L:
            counts["positive by short reflections"] += freq[key]
            continue
        d, ncos = exact_base(red)
        assert d >= max(L,lo)
        if d > L:
            counts["positive by full count"] += freq[key]
            continue
        detail = verify_zero(red,ncos)
        zeros.append((freq[key],detail))
        if detail["witness"] is None:
            counts["zero, no witness"] += freq[key]
        else:
            decisive.append((freq[key],detail))
            counts["decisive, %d survivors" % detail["survivors"]] += freq[key]
            if not detail["survivors"]:
                print("COUNTEREXAMPLE",detail,flush=True)
    print(J,C,"classified",dict(counts),"zero classes",len(zeros),
          "decisive classes",len(decisive),flush=True)
    if zeros:
        print("zero sample",zeros[0],flush=True)
    if decisive:
        print("decisive sample",min(decisive,key=lambda t:(t[1]["survivors"],-t[1]["positive_up"])),flush=True)

shuffled_stars("0134","ab","30a4a30a","30b4b30b","0134",5)
shuffled_stars("01345","2","30242302","30252302","0135",4)
```
