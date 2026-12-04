```python
from itertools import combinations
from collections import Counter
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.optimize import linprog

def cycle_sets(n, r):
    # Subtracting 0,1,...,r-1 from a sorted independent r-set removes the gaps.
    return np.fromiter((sum(1 << (x+i) for i,x in enumerate(z))
                        for z in combinations(range(n-r+1), r)
                        if not (z[0] == 0 and z[-1] == n-r)), dtype=np.int64)

def crosses(e, f):
    a,b = e
    c,d = f
    return a < c < b < d or c < a < d < b

def planar(chords):
    # A Hamiltonian cycle is a Jordan curve: crossing chords need opposite pages.
    colors = {}
    for e in chords:
        if e in colors:
            continue
        colors[e] = 0
        stack = [e]
        while stack:
            a = stack.pop()
            for b in chords:
                if crosses(a,b):
                    if b in colors:
                        if colors[b] == colors[a]:
                            return False
                    else:
                        colors[b] = 1-colors[a]
                        stack.append(b)
    return True

def experiment(n, k):
    # Three intact 8-cells, followed at order 29 by one 5-cell.
    # The Hamiltonian cycle supplies successive edges and the last-to-first edge.
    seed = {(s+a,s+b) for s in (0,8,16) for a,b in ((0,7),(1,5),(2,6))}
    if n == 29:
        seed.add((24,28))
    edges = [e for e in combinations(range(n),2) if 3 <= e[1]-e[0] <= n-3]
    em = {e:(1 << e[0]) | (1 << e[1]) for e in edges}
    masks = {r:cycle_sets(n,r) for r in (k-1,k,k+1)}
    def hitmap(S):
        return {e:int.from_bytes(np.packbits((S & b) == b, bitorder="little").tobytes(),
                                  "little") for e,b in em.items()}
    hits = hitmap(masks[k+1])
    allbad = (1 << len(masks[k+1]))-1
    maps = [{e:tuple(sorted(((a+sgn*e[0])%n, (a+sgn*e[1])%n))) for e in edges}
            for a in range(n) for sgn in (1,-1)]
    def canonical(C):
        return min(tuple(sorted(f[e] for e in C)) for f in maps)
    def surviving(S,C):
        for e in C:
            S = S[(S & em[e]) != em[e]]
        return S

    # Census at fixed chord count, within zero, one or two chord replacements.
    hosts = {}
    labeled = Counter()
    for r in range(3):
        for deleted in combinations(sorted(seed),r):
            base = seed.difference(deleted)
            occupied = sum(em[e] for e in base)
            missing = allbad
            for e in base:
                missing &= ~hits[e]
            new = [e for e in edges if e not in seed and not em[e] & occupied]
            for added in combinations(new,r):
                if r == 2 and em[added[0]] & em[added[1]]:
                    continue
                left = missing
                for e in added:
                    left &= ~hits[e]
                if left:
                    continue
                C = tuple(sorted(base.union(added)))
                if not planar(C):
                    continue
                labeled[r] += 1
                K = canonical(C)
                if K not in hosts:
                    assert len(surviving(masks[k], K)) > 0
                    hosts[K] = r
    print("n,alpha", n,k, "labeled at radii 0,1,2:", [labeled[r] for r in range(3)],
          "dihedral classes by minimum radius:", dict(Counter(hosts.values())), flush=True)

    def tight_windows(C):
        total = 0
        for s in range(n):
            loc = {((a-s)%n,(b-s)%n) for a,b in C if (a-s)%n < 8 and (b-s)%n < 8}
            total += all(any(a in z and b in z for a,b in loc)
                         for z in path4)
        return total
    path4 = [set(j+x for j,x in enumerate(z)) for z in combinations(range(5),4)]
    rank = {C:tight_windows(C) for C in hosts}
    print("number of tight consecutive 8-windows:", sorted(Counter(rank.values()).items()))
    # Test the three hosts with fewest tight 8-windows in each radius stratum.
    selected = [C for r in range(3)
                for C in sorted((C for C in hosts if hosts[C] == r),
                                key=lambda C:(rank[C],C))[:3]]
    for C in selected:
        free = sorted(set(range(n)).difference(v for e in C for v in e))
        pairs = [e for e in combinations(free,2) if e[1]-e[0] not in (1,n-1)
                 and planar(C+(e,))]
        S = surviving(masks[k], C)
        if 8*k != 3*n:
            S = np.concatenate((S,surviving(masks[k-1],C)))
        A = np.array([np.ones(len(S), dtype=np.int8)]
                     + [((S >> v) & 1) for v in range(n)], dtype=np.int8)
        B = np.array([((S & ((1<<a)|(1<<b))) == ((1<<a)|(1<<b)))
                      for a,b in pairs], dtype=np.int8).reshape((len(pairs),len(S)))
        # Every legal matching is covered if every individually drawable pair can
        # simultaneously have overlap in [1/8,1/4]. Adjacent pairs only allow
        # a long path and have overlap zero without a constraint.
        res = linprog(np.zeros(len(S)), A_eq=A, b_eq=[8]+[3]*n,
                      A_ub=np.vstack((-B,B)), b_ub=[-1]*len(B)+[2]*len(B),
                      method="highs-ds")
        tag = (hosts[C],rank[C],len(pairs))
        if not res.success:
            print("stronger simultaneous test unresolved:",tag,C,res.message,flush=True)
            continue
        js = np.flatnonzero(res.x > 0)
        q = [Fraction(float(res.x[j])).limit_denominator(10**8) for j in js]
        D = lcm(*(x.denominator for x in q))
        ws = [x.numerator*(D//x.denominator) for x in q]
        support = [(int(S[j]),w) for j,w in zip(js,ws)]
        assert all(w > 0 for s,w in support) and sum(ws) == 8*D
        assert all(sum(w for s,w in support if s >> v & 1) == 3*D for v in range(n))
        assert all(D <= sum(w for s,w in support if (s>>a)&(s>>b)&1) <= 2*D
                   for a,b in pairs)
        print("exact universal certificate (radius,windows,pairs), denominator, support size:",
              tag,8*D,len(js),flush=True)
    print("seed in canonical labels:",next(C for C,r in hosts.items() if not r))

for n,k in [(24,9),(29,11)]:
    experiment(n,k)
```
