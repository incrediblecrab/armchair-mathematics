```python
from itertools import permutations
from collections import Counter
from fractions import Fraction
from time import monotonic
import numpy as np

start = monotonic()
deadline = start + 255

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length() - 1
        x ^= b

def rot(x, s, n):
    return ((x << s) | (x >> (n - s))) & ((1 << n) - 1)

def reps(n):
    return [x for x in range(1, 1 << n)
            if all(x <= rot(x, s, n) for s in range(1, n))]

def embed(T):
    a = [0]
    for j in bits(T):
        a += [v | (1 << j) for v in a]
    return a

lines = tuple(sum(1 << ((i - p) % 7) for p in (0, 1, 3)) for i in range(7))
systems = sorted({tuple(sorted(sum(1 << perm[j] for j in bits(L)) for L in lines))
                  for perm in permutations(range(7))})
assert len(systems) == 30
ie = np.zeros((128, len(systems)), dtype=np.int64)
for h, sys in enumerate(systems):
    unions = [0]
    for L in sys:
        unions += [x | L for x in unions]
    for I in range(1, 128):
        ie[unions[I], h] += 1 if I.bit_count() % 2 else -1

def exact_weights(M, k):
    w = M.copy()
    for j in range(k):
        a = w.reshape(-1, 2 << j)
        a[:, :1 << j] -= a[:, 1 << j:]
    assert w.min() >= 0 and w.sum() == M[0]
    return list(map(int, w))

def clique(w, target):
    # A clique containing a singleton mask is bounded by that label's star.
    labels = sorted((m for m in range(1, len(w)) if w[m] and m.bit_count() >= 2),
                    key=lambda m: (-w[m], m.bit_count(), m))
    weights = [w[m] for m in labels]
    N = len(labels)
    if sum(weights) <= target:
        return target, (), 0
    dis = [sum(1 << j for j, b in enumerate(labels) if not a & b) for a in labels]
    sub = [sum(1 << j for j, b in enumerate(labels) if a & b == b) for a in labels]
    best, sol, nodes = target, (), 0

    def branch(P, base, picked):
        nonlocal best, sol, nodes
        nodes += 1
        if nodes % 1024 == 0 and (nodes >= 100000 or monotonic() > deadline):
            raise TimeoutError
        forced = 0
        for i in bits(P):
            if not (P & dis[i]):
                forced |= 1 << i
                base += weights[i]
        picked |= forced
        P ^= forced
        if base > best:
            best, sol = base, tuple(labels[i] for i in bits(picked))
        if not P:
            return
        # Partition candidates into classes of pairwise disjoint masks.
        # At most the heaviest member of each class can contribute.
        Q, upper = P, base
        while Q:
            i = (Q & -Q).bit_length() - 1
            upper += weights[i]
            if upper > best:
                break
            Q ^= 1 << i
            R = Q & dis[i]
            while R:
                b = R & -R
                Q ^= b
                R = (R ^ b) & dis[b.bit_length() - 1]
        if upper <= best:
            return
        i = (P & -P).bit_length() - 1
        b = 1 << i
        branch(P & ~b & ~dis[i], base + weights[i], picked | b)
        # If i is absent, its subsets can be omitted: adjoining i whenever
        # one of those subsets is present preserves every intersection.
        branch(P & ~sub[i], base, picked)

    branch((1 << N) - 1, 0, 0)
    return best, sol, nodes

def run():
    n, D = 7, 11
    seed = []
    BW = [127 ^ rot(D, j, n) for j in range(n)]
    for S in range(128):
        mask = sum(1 << j for j, b in enumerate(BW) if S & b == b)
        if any(mask & L == L for L in lines):
            seed.append(S)
    assert all(any(A & C & b == b for b in BW) for A in seed for C in seed)
    print("seed member bitsets:", seed, "common witness labels:",
          [j for j,b in enumerate(BW) if all(S & b == b for S in seed)], flush=True)

    for n in range(7, 14):
        masks = reps(n)
        Ds = [x for x in masks if 3 <= x.bit_count() <= n-4
              and (x & ~rot(x, 1, n)).bit_count() <= 3]
        Ts = {k:[x for x in masks if x.bit_count() == k] for k in {7,min(n,9)}}
        E = {k:np.array([embed(T) for T in v]) for k,v in Ts.items()}
        k = min(n, 9)
        count = Counter()
        best_strict, record = Fraction(0), None
        for D in Ds:
            if monotonic() > deadline:
                print("partial n", n, dict(count), "best strict Fano", best_strict, record)
                return
            A = [(1 << n) - 1]
            for j in range(n):
                y = rot(D, j, n)
                A += [v & y for v in A]
            M = np.array([1 << x.bit_count() for x in A], dtype=np.int64)
            target = 1 << D.bit_count()
            C = M[E[7]] @ ie
            count["D"] += 1
            count["Fano"] += C.size
            count["Fano ties"] += int((C == target).sum())
            if C.max() > target:
                i,h = np.unravel_index(C.argmax(), C.shape)
                print("FANO WIN", n, "D", list(bits(D)), "T", list(bits(Ts[7][i])),
                      "minimal local masks", systems[h], "size", int(C[i,h]), "target", target)
                return
            lesser = np.where(C < target, C, 0)
            i,h = np.unravel_index(lesser.argmax(), lesser.shape)
            r = Fraction(int(lesser[i,h]), target)
            if r > best_strict:
                best_strict = r
                record = (D, Ts[7][i], systems[h], int(C[i,h]), target)
            for T, m in zip(Ts[k], M[E[k]]):
                w = exact_weights(m,k)
                assert all(sum(w[v] for v in range(len(w)) if v >> j & 1) == target
                           for j in range(k))
                try:
                    opt, sol, nodes = clique(w,target)
                except TimeoutError:
                    count["clique unresolved"] += 1
                    continue
                count["clique solved"] += 1
                count["max nodes"] = max(count["max nodes"], nodes)
                if opt > target:
                    assert sum(w[v] for v in sol) == opt and all(a&b for a in sol for b in sol)
                    minimal = sorted(a for a in sol if not any(a != b and a&b == b for b in sol))
                    print("CLIQUE WIN", n, "D", list(bits(D)), "T", list(bits(T)),
                          "minimal local masks", minimal, "size", opt, "target", target)
                    return
        print("complete n", n, dict(count), "best strict Fano", best_strict,
              "(D,T,lines,size,target) bitsets", record, "sec", round(monotonic()-start,1), flush=True)

run()
```
