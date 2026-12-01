```python
# Exact exhaustive check: every simple binary matroid on at most 8 elements.
# A basis can be made the identity, so enumerate its remaining distinct columns.
import itertools, math, time
from collections import Counter

start = time.time()

def eulerian(n):
    a = [1]
    for k in range(2, n+1):
        b = [0]*k
        for j, c in enumerate(a):
            b[j] += (j+1)*c
            b[j+1] += (k-j-1)*c
        a = b
    return a

def boolean_F(n):
    a = [1]+[0]*n
    for k in range(1, n+1):
        for j, c in enumerate(eulerian(k)):
            a[j+1] += math.comb(n, k)*c
    return a

BF = [boolean_F(k) for k in range(9)]

def flats_binary(columns):
    level, seen, answer = [(0, ())], {0}, []
    while level:
        nxt = []
        for mask, basis in level:
            answer.append((mask, len(basis)))
            cosets = {}
            for i, v in enumerate(columns):
                if mask >> i & 1:
                    continue
                w = v
                for b in basis:
                    w = min(w, w ^ b)
                cosets[w] = cosets.get(w, 0) | (1 << i)
            for w, added in cosets.items():
                new = mask | added
                if new not in seen:
                    seen.add(new)
                    nxt.append((new, tuple(sorted(basis+(w,), reverse=True))))
        level = nxt
    return answer

def H_exact(columns):
    flats = flats_binary(columns)
    r = flats[-1][1]
    F = {}
    rank_sums = [[0]*(j+1) for j in range(r)]
    for mask, k in flats[:-1]:
        if mask.bit_count() == k:
            f = BF[k][:]
        else:
            f = [0]*(k+1)
            sub = (mask-1) & mask
            while True:
                if sub in F:
                    j, p = F[sub]
                    sign = -(-1)**(k-j)
                    for a, c in enumerate(p):
                        for b in range(k-j+1):
                            f[a+b] += sign*c
                if sub == 0:
                    break
                sub = (sub-1) & mask
        assert f == f[::-1] and min(f) >= 0
        F[mask] = (k, f)
        for a, c in enumerate(f):
            rank_sums[k][a] += c
    h = [0]*r
    for j, p in enumerate(rank_sums):
        sign = -(-1)**(r-j)
        for a, c in enumerate(p):
            for b in range(r-j):
                h[a+b] += sign*c
    assert h == h[::-1]
    return h

def gamma(h):
    d, remainder, g = len(h)-1, h[:], []
    for i in range(d//2+1):
        c = remainder[i]
        g.append(c)
        for j in range(d-2*i+1):
            remainder[i+j] -= c*math.comb(d-2*i, j)
    assert not any(remainder)
    return g

def exact_certificate(g):
    g = g[:]
    while len(g)>1 and g[-1] == 0:
        g.pop()
    assert g[0]>0 and min(g)>=0, g
    if len(g)<=2:
        return True, None
    if len(g)==3:
        discriminant = g[1]**2-4*g[0]*g[2]
    elif len(g)==4:
        d, c, b, a = g
        discriminant = (
            b*b*c*c-4*a*c**3-4*b**3*d
            -27*a*a*d*d+18*a*b*c*d
        )
    else:
        raise ValueError("This certificate covers gamma degree at most three")
    return discriminant >= 0, discriminant

assert H_exact([1, 2, 4, 7]) == [3, 11, 3]
assert H_exact([1, 2, 4, 8, 16]) == [1, 26, 66, 26, 1]

counts, unique = Counter(), set()
failure = None
complete = True
for r in range(5, 9):
    identity = [1 << j for j in range(r)]
    available = [v for v in range(1, 1 << r) if v & (v-1)]
    for k in range(9-r):
        for extra in itertools.combinations(available, k):
            if time.time()-start > 250:
                complete = False
                break
            columns = identity+list(extra)
            h = H_exact(columns)
            g = gamma(h)
            ok, discriminant = exact_certificate(g)
            counts[(r, len(columns))] += 1
            unique.add(tuple(h))
            if not ok:
                failure = columns, h, g, discriminant
                print("EXACT FAILURE:", failure, flush=True)
                break
        if failure or not complete:
            break
    print("Completed rank", r, "elapsed", round(time.time()-start, 2),
          flush=True)
    if failure or not complete:
        break

print("Enumeration complete:", complete)
print("Counts by (rank, ground-set size):", dict(sorted(counts.items())))
print("Total representations checked exactly:", sum(counts.values()))
print("Distinct H polynomials:", len(unique))
print("Counterexample:", failure)
print("Ranks <=4 require no enumeration: gamma-positivity makes gamma linear.")
print("Elapsed:", round(time.time()-start, 2))
``` 

