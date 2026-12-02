```python
from itertools import product
from collections import Counter
from math import comb, gcd, prod

# H = C_n^r x C_M, r=2n+1. Use r axes, d=n+1 singleton
# markers, and F copies of f=(0,1). The first d axes are special;
# the remaining n are indexed by t=0,...,n-1. Each axis occurs n-1 times.
# Marker j has special coordinates -(a+b*[i=j]) and uniform coordinates -t.
# Cyclic tags are specified by CRT: 0 mod n on axes, 1 mod n on markers.
# Mod m the tags are h on special axes, v[t] on uniform axes, u on markers.

for n in (3, 4, 5):
    m, r, d = 2*n-1, 2*n+1, n+1
    M = n*m
    F, L = M-1-n, 2*M-1
    assert r*(n-1) + d + F == L
    units = [s for s in range(m) if gcd(s, m) == 1]

    # Sum zero on the short coordinates forces the axis multiplicities
    # uniquely once a subset of w markers is specified.
    def special(w, a, b):
        return w*((a*w+b) % n) + (d-w)*((a*w) % n)

    # Bucket all uniform-axis tag vectors by their exact correction mod m.
    # Row t=0 never participates in a zero sum, so its label is free.
    buckets = {}
    for tail in product(range(m), repeat=n-1):
        key = tuple(sum(((t*w) % n)*tail[t-1] for t in range(1,n)) % m
                    for w in range(1,d+1))
        buckets.setdefault(key, []).append(tail)

    hist, best, witness = Counter(), -1, None
    for a,b,h,u in product(range(n), range(n), range(m), range(m)):
        # Require the cyclic sum before fillers to be in [1,n].
        # Since it is w mod n, the only possible value is 1+(w-1)%n.
        key = tuple((1+(w-1)%n - w*u - h*special(w,a,b)) % m
                    for w in range(1,d+1))
        for tail in buckets.get(key, ()):
            for v0 in range(m):
                v = (v0,) + tail
                # Every axis and marker has short-component order n
                # (the markers have coordinate -1 on uniform axis t=1).
                # Thus a term has order M exactly when its mod-m tag is a unit.
                size = Counter({1: F})
                size[h] += d*(n-1)
                size[u] += d
                for c in v:
                    size[c] += n-1
                # Mod m, any fiber over 1 must use a single unit tag s.
                # This upper bound is attained: mod n give the retained axes
                # value 1 (use 0 on unretained axes). If markers are retained,
                # their common deficit is corrected by the cyclic coefficient,
                # since their cyclic tags are 1 mod n. That coefficient is
                # unrestricted unless f is retained, in which case u != 1.
                assert u != 1
                score, s = max((size[x], x) for x in units)
                hist[score] += 1
                if score > best:
                    best, witness = score, (a,b,h,u,v,s)
    assert witness is not None
    a,b,h,u,v,s = witness

    # Independent indexed zero-sum count in the best full construction,
    # including the binomial choices for repeated axes and fillers.
    crt = lambda x,y: next(z for z in range(x,M,n) if z % m == y)
    indexed = 0
    prefill = []
    for w in range(d+1):
        counts = ([((a*w+b) % n)]*w + [(a*w) % n]*(d-w)
                  + [(t*w) % n for t in range(n)])
        tags = [crt(0,h)]*d + [crt(0,c) for c in v]
        z = (w*crt(1,u) + sum(k*c for k,c in zip(counts,tags))) % M
        prefill.append(z)
        j = (-z) % M
        if j <= F:
            indexed += comb(d,w)*prod(comb(n-1,k) for k in counts)*comb(F,j)
    assert indexed == 1  # just the empty subsequence
    print(f"n={n} M={M} L={L} strict_constructions={sum(hist.values())}")
    print("exact fiber maximum histogram:", sorted(hist.items()))
    print("best:", best, "deficit:", L-best, "(a,b,h,u,v,s):", witness)
    print("prefiller residues by marker weight:", prefill,
          "indexed nonempty H-zero-sums:", indexed-1)
```
