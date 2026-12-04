```python
from math import comb, isqrt, log2
from itertools import groupby
from time import monotonic
from sympy import Matrix

n, mid = 8278, 4139
start = monotonic()

def interval(a, b):
    return ((1 << (b-a+1))-1) << a if a <= b else 0

def positions(s):
    while s:
        b = s & -s
        yield b.bit_length()-1
        s ^= b

def runs(mask):
    return [(g[0], g[-1]) for _, it in groupby(enumerate(positions(mask)), lambda z:z[1]-z[0])
            for g in [[v for _, v in it]]]

free = interval(490, 2068) | interval(2072, 3906)
assert free.bit_count() == 3414
bands = {}
for p in range(n//3+1, n):
    if any(p%d == 0 for d in range(2, isqrt(p)+1)):
        continue
    a, h = divmod(n, p)
    if h >= 3:
        bands[p] = sum(interval(b*p, min(mid-1, b*p+h)) for b in range(a+1))

class Unfinished(Exception):
    pass

def project(active, primes):
    # S_k = F(k)+F(n-k) belongs to {0,1,2}. The even centered
    # moments impose two modular equations on S for each prime.
    ks = list(positions(active))
    m = len(ks)
    B = [[int(i == j) for j in range(m)] for i in range(m)]
    index = 1
    equations = []
    for p in primes:
        a, h = divmod(n, p)
        w = []
        for k in ks:
            b, u = divmod(k, p)
            w.append((-1)**k*comb(a,b)*comb(h,u) % p if u <= h else 0)
        for row in (w, [c*(n-2*k)**2 % p for c,k in zip(w,ks)]):
            equations.append((p,row))
            v = [sum(x*y for x,y in zip(b,row)) % p for b in B]
            if not any(v):
                continue
            t = min((i for i in range(m) if v[i]), key=lambda i: sum(x*x for x in B[i]))
            inv = pow(v[t], -1, p)
            pivot = B[t]
            for i in range(m):
                if i != t and v[i]:
                    z = (v[i]*inv+p//2) % p-p//2
                    B[i] = [x-z*y for x,y in zip(B[i],pivot)]
            B[t] = [p*x for x in pivot]
            index *= p

    B = Matrix(sorted(B, key=lambda b:sum(x*x for x in b))).lll().tolist()
    B = [[int(x) for x in b] for b in B]
    assert all(sum(x*y for x,y in zip(b,row)) % p == 0
               for b in B for p,row in equations)

    # Exact closest-vector enumeration, centered at (1,...,1).
    # All ternary sums are in the closed ball of squared radius m.
    V = B + [[1]*m]
    G = [[sum(x*y for x,y in zip(v,w)) for w in V[:i+1]] for i,v in enumerate(V)]
    det = [1]
    for j in range(m):
        d = G[j][j]
        assert d > 0
        for i in range(j+1,m+1):
            c = G[i][j]
            for h in range(j+1,i+1):
                G[i][h] = (d*G[i][h]-c*G[h][j]) // det[-1]
        det.append(d)
    assert det[-1] == index**2

    z = [0]*m
    keep = nodes = solutions = 0
    saw_zero = False
    def visit(j, budget, off):
        nonlocal keep, nodes, solutions, saw_zero
        nodes += 1
        if nodes % 8192 == 0 and (nodes >= 2_000_000 or monotonic()-start > 225):
            raise Unfinished
        if j < 0:
            s = [sum(t*b[k] for t,b in zip(z,B) if t) for k in range(m)]
            if all(0 <= x <= 2 for x in s):
                solutions += 1
                saw_zero |= not any(s)
                keep |= sum(1 << k for k,x in zip(ks,s) if x)
            return
        d, prev = det[j+1], det[j]
        cap = budget*prev
        r = isqrt(cap)
        shift = off[j]
        lo, hi = -( (r+shift)//d ), (r-shift)//d
        for u in range(lo, hi+1):
            e = u*d+shift
            new, rem = divmod(cap-e*e, d)
            assert rem == 0
            z[j] = u
            visit(j-1, new, [off[h]+u*G[j][h] for h in range(j)] if u else off)
        z[j] = 0
    visit(m-1, m*det[-1], [-G[m][h] for h in range(m)])
    assert saw_zero and keep & ~active == 0
    return keep, nodes, solutions

failed = set()
passes = 0
while monotonic()-start < 210:
    small = {p:s for p,b in bands.items() if 0 < (s := b & free).bit_count() <= 65}
    options = []
    for s in set(small.values()):
        m = s.bit_count()
        ps = tuple(sorted((p for p,t in small.items() if not t & ~s), reverse=True))
        if (s,ps) in failed:
            continue
        # This score selects windows only; it is never used to reject a branch.
        bits = sum(min(2,small[p].bit_count())*log2(p) for p in ps)
        if bits >= 2.02*m:
            options.append((m,-bits,s,ps))
    if not options:
        print("No further dense window of at most 65 pairs.")
        break
    m, _, s, ps = min(options)
    try:
        kept, nodes, count = project(s, ps)
    except Unfinished:
        failed.add((s,ps))
        print("deferred without elimination:", m, ps, flush=True)
        continue
    passes += 1
    removed = (s ^ kept).bit_count()
    if not removed:
        failed.add((s,ps))
    free &= ~(s ^ kept)
    print("window", ps, "pairs", m, "lattice nodes", nodes,
          "ternary sums", count, "removed", removed, "left", free.bit_count(), flush=True)

print("completed windows:", passes, "remaining inclusive intervals:", runs(free))
```
