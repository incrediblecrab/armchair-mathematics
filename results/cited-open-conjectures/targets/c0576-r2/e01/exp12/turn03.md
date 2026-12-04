```python
from fractions import Fraction as Q
from math import comb

def subspaces(n):
    # A mask has bit v-1 set for each nonzero vector v in the subspace.
    spaces = [0]
    for i in range(n):
        size = 1 << i
        new = []
        for U in spaces:
            pts = [0] + [v for v in range(1, size) if U & (1 << (v-1))]
            unused = set(range(size))
            while unused:
                v = min(unused)
                coset = [v ^ p for p in pts]
                unused.difference_update(coset)
                new.append(U | sum(1 << (size+w-1) for w in coset))
        spaces.extend(new)
    return sorted(spaces, key=int.bit_count)

def dim(U):
    return U.bit_count().bit_length()

def binom(x, j):
    p = Q(1)
    for i in range(j):
        p = p*(x-i)/(i+1)
    return p

def interpolate(vals, x):
    ans = 0
    j = 0
    while vals:
        ans += binom(x, j)*vals[0]
        vals = [v-u for u,v in zip(vals, vals[1:])]
        j += 1
    return ans

def check(spaces, n, k=None):
    K = 0 if k is None else (1 << ((1 << k)-1))-1
    flats = [U for U in spaces if U and (k is None or k-dim(U & K) != 1)]
    rank = {U: dim(U)-int(k is not None and U & K == K) for U in flats}
    top = flats[-1]
    d = rank[top]-1
    lower = {U: [V for V in reversed(flats[:i]) if V & U == V]
             for i,U in enumerate(flats)}

    # Compute chi(O(-a*alpha-b*beta)) without characteristic coefficients.
    # B=beta is the reduced normal crossings union of divisors indexed by
    # nonempty proper flats avoiding e. Intersections are indexed by chains.
    # On a chain stratum beta comes from the bottom restriction and alpha
    # from the top contraction; intermediate wonderful factors have chi(O)=1.
    vals = {}
    def row(U, a):
        e = U & -U
        def chi_alpha(t):
            return 1 if not a else (-1)**t * comb(a-1, t)
        w = {G: chi_alpha(rank[U]-1-rank[G]) for G in lower[U] if not G & e}
        for G in w:  # decreasing dimension: sum alternating chain contributions
            if w[G]:
                for H in lower[G]:
                    w[H] -= w[G]
        terms = [(v, vals[G]) for G,v in w.items() if v]
        out = [chi_alpha(rank[U]-1)]
        for b in range(d):
            out.append(out[-1] - sum(v*f[b] for v,f in terms))
        return out
    for U in flats:
        vals[U] = row(U, 0)
    rows = [vals[top]] + [row(top, a) for a in range(1,d+1)]

    def elem(indices):
        p = [1]
        for i in indices:
            p = [u+(1 << i)*v for u,v in zip(p+[0], [0]+p)]
        return p
    if k is None:
        mu = elem(range(1,n))
    else:
        left, right = elem(range(1,k))[:-1], elem(range(k,n))
        mu = [sum(u*v for i,u in enumerate(left) for h,v in enumerate(right)
                  if i+h == j) for j in range(d+1)]
    for a,r in enumerate(rows):
        for b,f in enumerate(r):
            signed = sum(mu[j]*binom(b+j-1,j)*binom(a-1,d-j) for j in range(d+1))
            assert signed == (-1)**d * f
    # By (1.4) the grid determines the entire bivariate Euler polynomial.
    # At half-integral b this interpolation computes a line bundle Euler
    # characteristic because beta/2 is integral (all flat atom counts odd).
    atoms = [U for U in flats if rank[U] == 1]
    assert all(sum(V & U == V for V in atoms) % 2 for U in flats)
    half = [(-1)**d * interpolate(r,Q(1,2)) for r in rows[:3]]
    assert all(s.denominator == 1 for s in half)
    print("parent PG(%d,2), k=%s, rank=%d, grid=%dx%d, half scores a=0,1,2: %s"
          % (n-1,k,d+1,d+1,d+1,[int(s) for s in half]))

check(subspaces(5),5)
spaces = subspaces(6)
for k in range(2,7):
    check(spaces,6,k)
```
