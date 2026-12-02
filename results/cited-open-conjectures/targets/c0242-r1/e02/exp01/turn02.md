```python
from collections import Counter
from itertools import combinations
from math import comb, gcd, prod
from sympy import prevprime

# Extend the same five-weight search to the entire grid for these t.
# Reflect so that a=m-r is a selected weight of maximum radius r.
# If b is another selected weight, Vandermonde equality requires
# C(n,b)/C(n,a) = prod_{z != a,b}|a-z| / prod_{z != a,b}|b-z|.
# Thus its reduced numerator is at most (2*r)^3. This filter uses no
# window assumption and discards only sets that cannot certify the masses.

P = 65537
names = ("anchors", "triples", "interlaced_mod01", "interlaced_mod0123",
         "exact_mirror", "exact_nonmirror")

def whole_grid(t):
    n = 4*t*t
    m = n//2
    assert n < P
    steps = []
    residues = [1]
    for k in range(m):
        u, v = n-k, k+1
        g = gcd(u, v)
        steps.append((u//g, v//g))
        residues.append(residues[-1]*u*pow(v, -1, P) % P)
    residues += residues[-2::-1]
    H = [residues]
    for j in range(1, 4):
        H.append([w*(n-2*k) % P for k, w in enumerate(H[-1])])
    h0, h1, h2, h3 = H
    ct = Counter()
    max_sites = 0

    for a in range(m):
        bound = (n-2*a)**3
        left = [a]
        num = den = 1
        for k in range(a, m):
            u, v = steps[k]
            g, h = gcd(num, v), gcd(den, u)
            num, den = (num//g)*(u//h), (den//h)*(v//g)
            if num > bound*den:
                break  # The ratio itself increases strictly up to the center.
            if num <= bound:
                left.append(k+1)
        if a % 997 == 0:
            ba = comb(n, a)
            for k in {a, min(m, a+3), min(m, a+7), m}:
                bk = comb(n, k)
                assert (k in left) == (bk//gcd(ba, bk) <= bound)

        sites = left[1:] + [n-k for k in reversed(left) if k != m]
        max_sites = max(max_sites, len(sites)+1)
        same = [k for k in sites if (k-a) % 2 == 0]
        opp = [k for k in sites if (k-a) % 2 == 1]
        if len(same) < 2 or len(opp) < 2:
            continue
        ct["anchors"] += 1
        ct["triples"] += comb(len(same), 2)
        pairs = {}
        for u, v in combinations(opp, 2):
            key = ((h0[u]+h0[v]) % P, (h1[u]+h1[v]) % P)
            pairs.setdefault(key, []).append((u, v))
        for b, c in combinations(same, 2):
            key = ((h0[a]+h0[b]+h0[c]) % P, (h1[a]+h1[b]+h1[c]) % P)
            for u, v in pairs.get(key, ()):
                if not u < b < v < c:
                    continue
                ct["interlaced_mod01"] += 1
                if any((row[a]+row[b]+row[c]-row[u]-row[v]) % P
                       for row in (h2, h3)):
                    continue
                ct["interlaced_mod0123"] += 1
                K = (a, u, b, v, c)
                W = {k: comb(n, k) for k in K}
                M = tuple(sum((-1 if k % 2 else 1)*W[k]*(n-2*k)**j for k in K)
                          for j in range(4))
                equal_products = len({W[k]*prod(abs(k-z) for z in K if z != k)
                                      for k in K}) == 1
                assert equal_products == (not any(M))
                if not any(M):
                    mirror = K == tuple(n-k for k in reversed(K))
                    ct["exact_mirror" if mirror else "exact_nonmirror"] += 1
                    print("CERTIFICATE:", n, K, M, flush=True)
    return ct, max_sites

total = Counter()
skipped = []
print("t n", *names, "max_sites_including_anchor", flush=True)
for t in range(46, 64):
    n = 4*t*t
    p = int(prevprime(n+2))
    if p > n-3:
        skipped.append(t)
        continue
    ct, peak = whole_grid(t)
    total.update(ct)
    print(t, n, *(ct[k] for k in names), peak, flush=True)
print("totals", {k: total[k] for k in names}, "prime-excluded t", skipped)
```
