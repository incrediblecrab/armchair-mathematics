```python
from pathlib import Path
from itertools import combinations
from collections import Counter
import math, random

path = Path("egz_lift_71bf0184.py")
if path.is_file():
    # The runner's script directory need not be its working directory.
    exec(compile(path.read_text(), str(path), "exec"), globals())
else:
    import numpy as np

    def cube(v):
        return sum(((v >> j) & 1) << (2*j) for j in range(5))

    def coords(g):
        return tuple((g >> (2*j)) & 3 for j in range(5))

    a = np.arange(1024, dtype=np.intp)
    neg = a ^ ((a & 341) << 1)
    SUB = a[None,:] ^ neg[:,None] ^ ((a[None,:] & neg[:,None] & 341) << 1)

    def coefficient(terms):
        D = np.zeros((21,4,4,4,4,4), dtype=np.int64)
        D[(0,)*6] = 1
        for i,g in enumerate(terms):
            h = min(i+1,20)
            D[1:h+1] += np.roll(D[:h], coords(g), axis=(1,2,3,4,5))
        return int(D[(20,0,0,0,0,0)])

    def verify_conflict(P, cert):
        lhs = rhs = 0
        for m in cert:
            assert m.bit_count() in (4,20) and not m >> len(P)
            sums = [sum(coords(g)[j] for i,g in enumerate(P) if m >> i & 1)
                    for j in range(5)]
            assert all(x % 4 == 0 for x in sums[:4]) and sums[4] % 2 == 0
            lhs ^= m
            rhs ^= 1 ^ ((sums[4]//2) & 1)
        assert lhs == 0 and rhs == 1

    def solve(P, lengths=(4,20)):
        n = len(P)
        assert all(0 <= g < 512 for g in P) and (4 not in lengths or n == 35)
        b = sum(((g >> 8) & 1) << i for i,g in enumerate(P))
        D = np.empty((n+1,1024), dtype=np.uint32)
        D[0].fill(0)
        D[0,0] = 1
        basis, cuts, t = {}, [], 0
        for _ in range(n+1):
            m = 0
            terms = [g ^ (((t >> i) & 1) << 9) for i,g in enumerate(P)]
            for i,g in enumerate(terms):
                D[i+1] = D[i] | (D[i][SUB[g]] << 1)
                k = next((h for h in lengths if int(D[i+1,0]) >> h & 1),0)
                if k:
                    u = 0
                    for j in range(i,-1,-1):
                        if not ((int(D[j,u]) >> k) & 1):
                            m |= 1 << j
                            u = int(SUB[terms[j],u])
                            k -= 1
                            assert int(D[j,u]) >> k & 1
                    assert k == u == 0
                    break
            if not m:
                assert coefficient(terms) == 0
                return t, (), cuts
            row, d, trace = m, 1 ^ (((b & m).bit_count()//2) & 1), 1 << len(cuts)
            assert ((m & t).bit_count() & 1) != d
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
            basis[row.bit_length()-1] = row,d,trace
            t = 0
            for p,(v,e,_) in sorted(basis.items()):
                if ((v & t).bit_count() & 1) != e:
                    t |= 1 << p
        raise AssertionError("rank bound exceeded")

lower = [0]*19 + [1 << (2*j) for j in range(5) for _ in range(3)]
assert coefficient(lower) == 0 and solve(lower,(20,))[0] == 0
assert coefficient(lower+[0]) == 1
print("Boundary control: N20(34 terms) = 0; N20(after adding zero) = 1.", flush=True)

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
    orbit, stack = {H}, [H]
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
assert len(seen) == math.comb(32,4)
print("28 distinct Boolean residues: labelled supports, orbits, (excluded,proof size) histogram:",
      len(seen), sum(hist.values()), sorted(hist.items()), flush=True)
print("Surviving cores:", len(survivors), survivors[:15], flush=True)
print("Shortest sampled core certificate (deleted vertices; hex masks on retained vertices in ascending order):",
      example, flush=True)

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
        for mode,s in stats.items():
            P = [cube(v) ^ (0 if mode=="cube" else shifts[v] if mode=="class shift"
                            else 2*cube(rng.randrange(16))) for v in V]
            t,cert,cuts = solve(P)
            if t is not None:
                terms = [g ^ (((t>>i)&1)<<9) for i,g in enumerate(P)]
                print("COUNTEREXAMPLE:", [coords(g) for g in terms],
                      "N20 =", coefficient(terms), flush=True)
                raise SystemExit
            s.append((len(cuts),len(cert),any(m.bit_count()==4 for m in cert)))
    print("Odd classes",odd,"(excluded, min/max cuts, min/max proof size, proofs using a 4-cut):",
          {k:(len(s),min(x[0] for x in s),max(x[0] for x in s),
              min(x[1] for x in s),max(x[1] for x in s),sum(x[2] for x in s))
           for k,s in stats.items()},flush=True)
```
