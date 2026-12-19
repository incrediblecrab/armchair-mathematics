```python
from itertools import combinations
from math import gcd
from pathlib import Path
from collections import Counter

previous = Path("witness-tails-vpfhbpd9")

def points(x):
    while x:
        bit = x & -x
        yield bit.bit_length() - 1
        x ^= bit

def rot(x, d, n):
    return ((x << d) & ((1 << n) - 1)) | (x >> (n - d))

def candidates(n):
    # Every minimum affine image contains 0: otherwise shifting right reduces it.
    seen = set()
    for B in sorted(1 + sum(1 << i for i in p)
                    for p in combinations(range(1, n), 4)):
        if B in seen:
            continue
        p = list(points(B))
        for u in range(1, n):
            if gcd(u, n) == 1:
                q = [i*u % n for i in p]
                seen.update(sum(1 << ((i-j) % n) for i in q) for j in q)
        others = {rot(B, d, n) for d in range(1, n)} - {B}
        numerators = sorted((32 >> (C & ~B).bit_count() for C in others),
                            reverse=True)
        if 2*sum(numerators[:6]) <= 32 and 3*sum(numerators) > 64:
            yield B

def star_counts(B, tr, n):
    # Bit j of a truth table represents the j-th subset of free coordinates.
    free = {i:j for j,i in enumerate(points(((1 << n)-1) ^ B))}
    k = len(free)
    s = min(k, 18)
    ones = (1 << (1 << s)) - 1
    cols = []
    for i in range(s):
        if i < 3:
            data = bytes([(0xaa, 0xcc, 0xf0)[i]]) * (1 << (s-3))
        else:
            run = 1 << (i-3)
            data = (bytes(run) + b'\xff'*run) * (1 << (s-i-1))
        cols.append(int.from_bytes(data, 'little'))
    patterns = []
    for d, C in enumerate(tr[1:], 1):
        need = sum(1 << free[i] for i in points(C & ~B))
        low = ones
        for i in points(need & ((1 << s)-1)):
            low &= cols[i]
        patterns.append((d, need >> s, low))
    t3 = t4 = 0
    pair3, pair4 = [0]*n, [0]*n
    for high in range(1 << (k-s)):
        active = [(d, v) for d, req, v in patterns if not req & ~high]
        ge1 = ge2 = ge3 = 0
        for _, v in active:
            ge3 |= ge2 & v
            ge2 |= ge1 & v
            ge1 |= v
        t3 += ge2.bit_count()
        t4 += ge3.bit_count()
        for d, v in active:
            pair3[d] += (ge2 & v).bit_count()
            pair4[d] += (ge3 & v).bit_count()
    assert all(pair3[d] == pair3[-d] and pair4[d] == pair4[-d]
               for d in range(1, n))
    return t3, t4, pair3, pair4

for n, expected in [(25, 23), (27, 43), (29, 47)]:
    Bs = list(candidates(n))
    assert len(Bs) == expected
    oldpath = previous / f"live{n}.txt"
    old = {}
    if oldpath.is_file():
        for line in oldpath.read_text().splitlines():
            mod, B, rs, size, *h = map(int, line.split())
            assert mod == n and rs == 1 << 3
            old[B] = (sum(h[2:]), sum(h[3:]))
        assert set(old) == set(Bs)
    star = 1 << (n-5)
    stats, worst = Counter(), {}
    def record(label, value, B, R=0, Q=0):
        if label not in worst or value > worst[label][0]:
            worst[label] = (value, B, R, Q)

    for B in Bs:
        tr = [rot(B, i, n) for i in range(n)]
        assert len(set(tr)) == n
        t3, t4, p3, p4 = star_counts(B, tr, n)
        assert not old or old[B] == (t3, t4)
        assert 3*t3 > star and 4*t4 <= star
        P = [[p3[(j-i) % n] for j in range(n)] for i in range(n)]
        triples, through = {}, [set() for _ in range(n)]
        reps = []
        # R is realizable iff the union of its translates has no fourth witness.
        for a,b,c in combinations(range(n), 3):
            U = tr[a] | tr[b] | tr[c]
            if sum(not (C & ~U) for C in tr) != 3:
                continue
            R = (1 << a) | (1 << b) | (1 << c)
            triples[R] = (a,b,c)
            for i in (a,b,c):
                through[i].add(R)
            if a == 0 and R == min(rot(R, (-i) % n, n) for i in (a,b,c)):
                reps.append((R,U))
        stats["realizable indexed R"] += len(triples)
        assert sum(len({rot(R,d,n) for d in range(n)}) for R,_ in reps) == len(triples)
        needed_branch = False
        for R,U in reps:
            a,b,c = triples[R]
            stats["R up to translation"] += 1
            triple = 1 << (n-U.bit_count())
            # Exact weight of all signatures of size >=3 meeting the forced R.
            root = 3*t3 - p3[b-a] - p3[c-a] - p3[c-b] + triple
            record("forced-root exact pool", root, B, R)
            if root <= star:
                stats["root prunes"] += 1
                continue
            needed_branch = True
            stats["roots needing branch"] += 1
            # Keep R as the only signature of size 3. Inclusion-exclusion for
            # size >=4 loses the exact-R weight in the triple term; restoring
            # exact R cancels this loss. Thus this too is an exact pool weight.
            only = 3*t4 - p4[b-a] - p4[c-a] - p4[c-b] + triple
            record("only R triple exact pool", only, B, R)
            branch_cap = only
            for Q in (through[a] | through[b] | through[c]) - {R}:
                common = R & Q
                s = common.bit_count()
                if s == 2:
                    i,j = points(common)
                    x = (R ^ common).bit_length()-1
                    y = (Q ^ common).bit_length()-1
                    cap = 2*t3 - P[i][j] + P[x][y]
                else:
                    assert s == 1
                    x,y = points(R ^ common)
                    i,j = points(Q ^ common)
                    cap = t3 + P[x][i] + P[x][j] + P[y][i] + P[y][j]
                # All allowed signatures either contain a common anchor or
                # contain a pair from (R\Q) x (Q\R).
                record(f"R,Q share {s} upper bound", cap, B, R, Q)
                stats[f"second-triple branches sharing {s}"] += 1
                branch_cap = max(branch_cap, cap)
            record("max cap after branching", branch_cap, B, R)
            if branch_cap > star:
                print("UNRESOLVED", n, hex(B), list(points(R)), branch_cap, flush=True)
                stats["unresolved roots"] += 1
        stats["B needing second-triple split"] += int(needed_branch)
    print("n", n, "B classes", len(Bs), "star", star,
          "previous histogram cross-check", bool(old), flush=True)
    print(dict(stats))
    for label,(v,B,R,Q) in worst.items():
        print(label, v, "/", star, "B", hex(B), "R", list(points(R)),
              "Q", list(points(Q)))
    print(flush=True)
```
