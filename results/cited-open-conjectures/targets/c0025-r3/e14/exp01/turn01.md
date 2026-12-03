```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from math import gcd

N = 18
bound = Fraction(89, 325)
U = [1]
for n in range(1, N + 1):
    U.append(U[-1] * 2**(n - 1) * (2**n - (-1)**n))

# Eigenvalue labels are orbits under alpha -> alpha^(-2).
# The points fixed by its d-th power form a cyclic group of order M.
def orbit_counts(d):
    M = 2**d - (-1)**d
    seen = bytearray(M)
    counts = Counter()
    for a in range(M):
        if seen[a]:
            continue
        x, length = a, 0
        while not seen[x]:
            seen[x] = 1
            length += 1
            x = -2*x % M
        if length == d:
            # Orbit product exponent is a*(1-(-2)^d)/3 in C_M.
            counts[((1 if d % 2 else -1) * a) % 3] += 1
    return counts

def partitions(s, lo=1):
    if s == 0:
        yield ()
    for r in range(lo, s + 1):
        for rest in partitions(s - r, r):
            yield (r,) + rest

@cache
def local(d):
    Q = 2**d
    entries = []
    for s in range(N//d + 1):
        for p in partitions(s):
            mult = Counter(p)
            ss = sum((2*i + 1)*r for i, r in enumerate(reversed(p)))
            c = Q**(ss - sum(m*(m+1)//2 for m in mult.values()))
            for m in mult.values():
                for j in range(1, m + 1):
                    c *= Q**j - (-1)**(d*j)
            # Five bits per possible block dimension suffice through n=18.
            shape = sum(1 << (5*(d*r - 1)) for r in p)
            entries.append((d*s, p, shape, all(r % 2 == 0 for r in p), c))
    return entries

# Integer coefficient at degree n is |U_n| times the class mass.
# The other indices are the multiset of block dimensions, determinant
# exponent in C_3, and whether every Jordan block length is even.
def blank():
    return [defaultdict(int) for _ in range(N + 1)]

def multiply(A, B):
    C = blank()
    for i, ai in enumerate(A):
        if not ai:
            continue
        for j in range(N - i + 1):
            if not B[j]:
                continue
            scale, rem = divmod(U[i+j], U[i]*U[j])
            assert rem == 0
            out = C[i+j]
            for (s, e, v), a in ai.items():
                a_scaled = a*scale
                for (t, f, w), b in B[j].items():
                    out[s+t, (e+f) % 3, v and w] += a_scaled*b
    return C

P = blank()
P[0][0, 0, True] = 1
labels6 = []
for d in range(1, N + 1):
    for e, count in orbit_counts(d).items():
        if d <= 6:
            labels6.extend([(d, e)]*count)
        B = blank()
        for w, p, shape, even, c in local(d):
            a, rem = divmod(U[w], c)
            assert rem == 0
            B[w][shape, e*sum(p) % 3, even] += a
        while count:
            if count & 1:
                P = multiply(P, B)
            count >>= 1
            if count:
                B = multiply(B, B)

@cache
def summand_mask(shape):
    mask, r = 1, 1
    while shape:
        for _ in range(shape & 31):
            mask |= mask << r
        shape >>= 5
        r += 1
    return mask

results = {}
for n in range(1, N + 1):
    masses = [0, 0, 0]
    for (_, e, _), a in P[n].items():
        masses[e] += a
    assert masses == [U[n]//3]*3, (n, masses)
    if n < 4:
        continue
    for k in range(1, n//2 + 1):
        for action in (("space", "unordered") if 2*k == n else ("space",)):
            missing = 0
            for (shape, e, even), a in P[n].items():
                if e or (summand_mask(shape) >> k) & 1:
                    continue
                # A swapping matrix doubles every Jordan length in
                # characteristic two; taking square roots permutes the labels.
                if action == "unordered" and even:
                    continue
                missing += a
            assert missing % gcd(3, n) == 0
            results[n, k, action] = Fraction(missing, U[n]//3)

# Independent rank-six fusion check using full labeled elementary divisors.
small = [{} for _ in range(7)]
def build6(i, n, key, det, c):
    if i == len(labels6):
        small[n][key] = (det, c)
        return
    d, e = labels6[i]
    for w, p, _, _, z in local(d):
        if w + n > 6:
            break
        build6(i+1, n+w, key+(p,), (det+e*sum(p)) % 3, c*z)

build6(0, 0, (), 0, 1)
print("PSU6 order:", U[6]//9)
for k in (1, 2, 3):
    marked = {
        tuple(tuple(sorted(x+y)) for x, y in zip(a, b))
        for a in small[k] for b in small[6-k]
    }
    for action in (("space", "unordered") if k == 3 else ("space",)):
        if action == "unordered":
            # All h are used, so permuting eigenvalue labels by square root
            # does not change the set of resulting classes.
            marked.update(tuple(tuple(2*r for r in p) for p in h) for h in small[3])
        assert marked <= small[6].keys()
        hist = Counter(c for key, (e, c) in small[6].items() if e == 0 and key not in marked)
        delta = sum((Fraction(3*m, c) for c, m in hist.items()), Fraction())
        assert delta == results[6, k, action]
        degree = U[6]//(U[k]*U[6-k])//(2 if action == "unordered" else 1)
        print("n=6", k, action, "degree", degree, "delta", delta,
              "PSU derangements", delta*(U[6]//9),
              "missing U-centralizers (order,multiplicity)", sorted(hist.items()))

assert results[4, 1, "space"] == Fraction(67, 160)
print("All three determinant masses verified in dimensions 1..18.")
print("actions tested:", len(results), "strictly above bound:", sum(v > bound for v in results.values()))
for kind in ("space", "unordered"):
    rows = [(v, n, k) for (n, k, a), v in results.items() if a == kind]
    best = min(v for v, _, _ in rows)
    print(kind, "minimum", best, "gap", best-bound, "at", [(n,k) for v,n,k in rows if v == best])
for k in range(1, N//2 + 1):
    rows = [(v,n) for (n,j,a),v in results.items() if j == k and a == "space"]
    best = min(v for v,n in rows)
    print("space k =", k, "minimum", best, "at n =", [n for v,n in rows if v == best])
for (n,k,a),v in results.items():
    if a == "unordered":
        print("unordered", n, "delta", v, "swap-only mass", results[n,k,"space"]-v)
    if v <= bound:
        print("AT OR BELOW BOUND:", n, k, a, v, "PSU order", U[n]//(3*gcd(n,3)),
              "derangements", v*(U[n]//(3*gcd(n,3))))
```
