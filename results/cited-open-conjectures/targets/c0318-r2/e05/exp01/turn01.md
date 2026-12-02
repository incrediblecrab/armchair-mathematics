```python
from functools import cache
from math import comb
from random import Random

def C(k):
    return comb(2*k, k) // (k+1)

def Hcoeff(k, r):
    # [z^k] H^r, where H = z/(1-H)
    return 0 if r > k else r * comb(2*k-r-1, k-r) // k

def test(n):
    m, u, M = n-2, n-1, n-3  # cyclic order 0,1,...,m,u
    chords = [(i,j) for i in range(n) for j in range(i+2,n)
              if (i,j) != (0,n-1)]
    bit = {p: 1 << k for k,p in enumerate(chords)}
    e, f = bit[0,m], bit[2,4]
    tip_end = {bit[i,u]: i for i in range(1,m)}
    tip = sum(tip_end)

    @cache
    def triang(i,j):
        if j-i <= 1:
            return (0,)
        out = []
        for k in range(i+1,j):
            sides = bit.get((i,k),0) | bit.get((k,j),0)
            right = triang(k,j)
            for a in triang(i,k):
                base = a | sides
                out.extend(base | b for b in right)
        return tuple(out)

    all_T = triang(0,n-1)
    assert len(all_T) == C(n-2)
    S, A, degree1, edges = set(), set(), [], []
    hist = [0]*M
    for x in all_T:
        assert x.bit_count() == M
        if x & e:
            S.add(x)
        if not x & f:
            continue
        inc = x & tip
        d = inc.bit_count()
        assert (d == 0) == bool(x & e)
        hist[d] += 1
        base = (x ^ inc) | e
        if d == 1:
            degree1.append(x)
            A.add(base)
        elif d == 2:
            lo = inc & -inc
            a,b = sorted((tip_end[lo], tip_end[inc ^ lo]))
            edges.append((base | bit[0,b], base | bit[a,m]))
    triang.cache_clear()
    del all_T
    assert len(S) == sum(hist) == C(M)
    assert A == {s for s in S if s & f}
    assert hist == [Hcoeff(M,d+1) for d in range(M)]

    # Each removed s has an actual chord-disjoint degree-1 witness.
    # No s containing f can have a witness at any cutoff.
    N = S - A
    unwitnessed = list(N)
    Random(n).shuffle(degree1)
    for x in degree1:
        unwitnessed = [s for s in unwitnessed if s & x]
        if not unwitnessed:
            break
    assert not unwitnessed

    # Reconstruct the run graph from the two completions of each outsider.
    adj = {s: [] for s in A}
    for v,w in edges:
        assert v != w and v in A and w in A
        adj[v].append(w)
        adj[w].append(v)
    assert all(1 <= len(ns) <= 2 for ns in adj.values())
    seen, runs = set(), 0
    for v in A:
        if v in seen:
            continue
        stack, endpoints = [v], 0
        seen.add(v)
        while stack:
            w = stack.pop()
            endpoints += len(adj[w]) == 1
            for y in adj[w]:
                if y not in seen:
                    seen.add(y)
                    stack.append(y)
        assert endpoints == 2
        runs += 1

    # Rotate reduced diagonals, not the restored ear or any boundary edge.
    perm = {}
    for (i,j), b in bit.items():
        if j <= m and b != e:
            p = tuple(sorted(((i+1) % (m+1), (j+1) % (m+1))))
            perm[b] = bit[p]
    shadow = set()
    for s in A:
        q, image = s ^ e, e
        while q:
            b = q & -q
            image |= perm[b]
            q ^= b
        shadow.add(image)
    assert len(shadow) == len(A) and shadow <= N
    t, c, h = len(A), runs, len(N - shadow)
    assert (t,c,h) == (C(M-1), C(M-2), C(M)-2*C(M-1))

    deficits = []
    for D in range(1,M):
        outsiders = sum(hist[1:D+1])
        deficit = len(N) - outsiders
        assert deficit == C(M) - sum(hist[:D+1]) == Hcoeff(M+1,D+3)
        deficits.append(deficit)
    assert t-c-h == -deficits[1] and deficits[-2:] == [1,0]
    print(f"n={n} star={len(S)} N={len(N)} (t,c,h)={(t,c,h)} "
          f"shortfalls[D=1..{M-1}]={deficits}", flush=True)

for n in range(8,16):
    test(n)
```
