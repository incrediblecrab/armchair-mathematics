```python
from pathlib import Path

src = r'''
import numpy as np

def cube(v):
    return sum(((v >> j) & 1) << (2*j) for j in range(5))

def coords(g):
    return tuple((g >> (2*j)) & 3 for j in range(5))

# Radix-four packed coordinates. The only carry in each digit is low+low.
a = np.arange(1024, dtype=np.intp)
neg = a ^ ((a & 341) << 1)
SUB = a[None, :] ^ neg[:, None] ^ ((a[None, :] & neg[:, None] & 341) << 1)

def coefficient(terms):
    # Independent unrestricted integer group-ring DP; C(35,17) fits int64.
    D = np.zeros((21,4,4,4,4,4), dtype=np.int64)
    D[(0,)*6] = 1
    for i,g in enumerate(terms):
        h = min(i+1,20)
        D[1:h+1] += np.roll(D[:h], coords(g), axis=(1,2,3,4,5))
    return int(D[(20,0,0,0,0,0)])

def verify_conflict(P, cert):
    xor = rhs = 0
    for m in cert:
        assert m.bit_count() in (4,20) and m >> len(P) == 0
        s = [sum((g >> (2*j)) & 3 for i,g in enumerate(P) if m >> i & 1)
             for j in range(5)]
        assert all(v % 4 == 0 for v in s[:4]) and s[4] % 2 == 0
        xor ^= m
        rhs ^= 1 ^ ((s[4]//2) & 1)
    assert xor == 0 and rhs == 1

def solve(P, lengths=(4,20)):
    P = tuple(map(int,P))
    n = len(P)
    assert all(0 <= g < 512 for g in P)
    # A 4-cut is valid at length 35: the complement has 31 terms,
    # and D(C4^5 + C16)=31 forces a disjoint 16-term zero sum.
    assert 4 not in lengths or n == 35
    b = sum(((g >> 8) & 1) << i for i,g in enumerate(P))
    D = np.empty((n+1,1024), dtype=np.uint32)
    D[0].fill(0)
    D[0,0] = 1
    basis, cuts = {}, []
    t = 0
    for _ in range(n+1):
        m = 0
        for i,g in enumerate(P):
            g ^= ((t >> i) & 1) << 9
            D[i+1] = D[i] | (D[i][SUB[g]] << 1)
            flags = int(D[i+1,0])
            k = next((k for k in lengths if flags >> k & 1), 0)
            if k:
                u = 0
                for j in range(i,-1,-1):
                    if int(D[j,u]) >> k & 1:
                        continue
                    m |= 1 << j
                    u = int(SUB[P[j] ^ (((t >> j) & 1) << 9), u])
                    k -= 1
                    assert int(D[j,u]) >> k & 1
                assert k == u == 0
                break
        if not m:
            terms = [g ^ (((t >> i) & 1) << 9) for i,g in enumerate(P)]
            assert coefficient(terms) == 0
            return t, (), cuts
        row = m
        d = 1 ^ (((b & m).bit_count()//2) & 1)
        assert ((t & m).bit_count() & 1) != d
        trace = 1 << len(cuts)
        cuts.append(m)
        while row and (p := row.bit_length()-1) in basis:
            v,e,c = basis[p]
            row ^= v
            d ^= e
            trace ^= c
        if not row:
            assert d == 1
            cert = tuple(v for j,v in enumerate(cuts) if trace >> j & 1)
            verify_conflict(P,cert)
            return None, cert, cuts
        basis[row.bit_length()-1] = (row,d,trace)
        t = 0
        for p,(v,e,_) in sorted(basis.items()):
            if ((t & v).bit_count() & 1) != e:
                t |= 1 << p
    raise AssertionError("exceeded rank bound")
'''
path = Path("egz_lift_71bf0184.py")
if not path.exists():
    with path.open("x") as f:
        f.write(src)
assert path.read_text() == src
from egz_lift_71bf0184 import *
from itertools import combinations
from collections import Counter
import random

lower = [0]*19 + [1 << (2*j) for j in range(5) for _ in range(3)]
assert coefficient(lower) == 0 and solve(lower,(20,))[0] == 0
print("Boundary control N20 at 34 terms, then after adding a zero:",
      coefficient(lower), coefficient(lower+[0]), flush=True)

# Exhaust all ways to delete four distinct vertices. The generators preserve
# the sets of indexed lifts: reflections/permutations on the first four axes,
# last-axis translation, and last-axis shears by one of the first four axes.
gens = [[x ^ (1 << j) for x in range(32)] for j in range(5)]
for j in range(3):
    gens.append([x ^ ((3 << j) if ((x >> j) ^ (x >> (j+1))) & 1 else 0)
                 for x in range(32)])
for j in range(4):
    gens.append([x ^ (((x >> j) & 1) << 4) for x in range(32)])

seen, hist, survivors = set(), Counter(), []
example = None
for H in combinations(range(32),4):
    if H in seen:
        continue
    orbit = {H}
    stack = [H]
    while stack:
        h = stack.pop()
        for p in gens:
            v = tuple(sorted(p[x] for x in h))
            if v not in orbit:
                orbit.add(v)
                stack.append(v)
    seen.update(orbit)
    P = [cube(v) for v in range(32) if v not in H]
    t,cert,cuts = solve(P,(20,))
    hist[(t is None,len(cert))] += 1
    if t is not None:
        survivors.append((H,len(orbit),t))
    elif example is None or len(cert) < len(example[1]):
        example = H,tuple(hex(m) for m in cert)
assert len(seen) == 35960
print("28 distinct Boolean residues: labelled supports, orbits, histogram (excluded,proof size), surviving cores:",
      len(seen), sum(hist.values()), sorted(hist.items()), survivors[:15],
      "total surviving orbits",len(survivors), flush=True)
print("Shortest sampled core certificate (deleted vertices; hex masks on remaining vertices in increasing order):",
      example, flush=True)

# Paired controls: identical mod-2 tables, first four high bits either zero,
# common within a residue, or independently chosen for every indexed term.
rng = random.Random(351104)
for odd in (7,9,15,23,31):
    stats = {mode:[] for mode in ("cube","class shift","indexed shift")}
    for trial in range(48):
        V = rng.sample(range(32),odd)
        for _ in range((35-odd)//2):
            v = rng.randrange(32)
            V.extend((v,v))
        rng.shuffle(V)
        assert sum(c % 2 for c in Counter(V).values()) == odd
        shifts = [2*cube(rng.randrange(16)) for _ in range(32)]
        for mode in stats:
            P = [cube(v) ^ (0 if mode=="cube" else shifts[v] if mode=="class shift"
                            else 2*cube(rng.randrange(16))) for v in V]
            t,cert,cuts = solve(P)
            if t is not None:
                terms = [coords(g ^ (((t>>i)&1)<<9)) for i,g in enumerate(P)]
                print("COUNTEREXAMPLE", odd,trial,mode,terms,"N20=0",flush=True)
                raise SystemExit
            stats[mode].append((len(cuts),len(cert),any(m.bit_count()==4 for m in cert)))
    print("odd classes",odd,"per mode: (excluded, min/max cuts, min/max proof size, proofs using length 4)",
          {k:(len(s),min(x[0] for x in s),max(x[0] for x in s),
              min(x[1] for x in s),max(x[1] for x in s),sum(x[2] for x in s))
           for k,s in stats.items()},flush=True)
```
