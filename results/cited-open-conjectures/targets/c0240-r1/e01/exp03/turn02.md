```python
from itertools import combinations
from math import comb

def ceildiv(a, b):
    return (a + b - 1) // b

def rot(D, t, n):
    return ((D << t) & ((1 << n) - 1)) | (D >> (n - t))

def submasks(D):
    Q = D
    while True:
        yield Q
        if not Q:
            return
        Q = (Q - 1) & D

def private_count(D, n):
    others = {rot(D, t, n) for t in range(n)} - {D}
    nonprivate = {Q for T in others for Q in submasks(D & T)}
    return (1 << D.bit_count()) - len(nonprivate)

def anchored_bases(n, d):
    # Every difference basis has a translate containing 0 and 1.
    for extra in combinations(range(2, n), d - 2):
        yield 3 | sum(1 << x for x in extra)

# Singleton obstruction, with b=n-d. A least frequent nonzero difference
# has multiplicity m <= floor(d(d-1)/(n-1)). Fix one pair realizing it.
# At most m-1 other translates contain the pair; kill each with one point
# of D outside that translate. All supersets of these <=m+1 points are private.
# Also, at least u=n-1-C(d,2) unordered pairs have unique difference up to sign.
# Count their private supersets level by level by double counting incidences.
def singleton_lb(n, d):
    b = n - d
    L = ceildiv(d * b, n - 1)
    u = max(0, n - 1 - comb(d, 2))
    by_levels = sum(ceildiv(u * comb(d-2, j-2), comb(j, 2))
                    for j in range(2, d+1))
    return max(1 << (L-1), by_levels)

# These finite parameter checks suffice: b <= (d-1)^2 by difference coverage.
# If b>=d>=20, then 2^(ceil(d/2)-1) >= (d-1)^2.
# If d>b>=8, then 2^(ceil(b/2)-1) >= b.
# If d>b and b<=7 and n-1>b(b-1), then L=b.
# Consequently any residual parameter has n<=19+18^2=343.
residual = [(n,d) for n in range(3,344) for d in range(2,n)
            if n-1 <= d*(d-1) and singleton_lb(n,d) < n-d]
print("Singleton parameter pairs not settled by the two bounds:", residual, flush=True)
for n,d in residual:
    vals = [private_count(D,n) for D in anchored_bases(n,d)
            if all(D & rot(D,t,n) for t in range(1,n))]
    print("singleton residual n,d,b,anchored cases,min/max private:",
          n, d, n-d, len(vals), (min(vals),max(vals)) if vals else None, flush=True)
    assert all(v >= n-d for v in vals)

# Singer obstruction for all perfect difference bases, independent of coordinates.
# Normalize the unit step to 1. A layer A+j for j outside t+R meets each
# of the r layers of D+t in exactly one point, hence meets D+t in <=r points.
# Choose r+1 points in each endpoint layer A and A+r-1, including their
# common point. These <=2r+1 points force both endpoints into t+R,
# which forces t=0 since 2(r-1)<n. Every superset inside D is private.
# |D| >= r(q+1)-C(r,2) by pairwise layer intersections.
# |E| <= n*2^(r-1): begin a covering progression at its first occupied point.
for q in range(5,17):
    n = q*q+q+1
    margins = []
    for r in range(2,n.bit_length()):
        assert r <= q and 2*(r-1) < n
        d_lb = r*(q+1)-comb(r,2)
        margins.append((1 << (d_lb-2*r-1)) - n*(1 << (r-1)))
    print("Singer q, minimum certified private surplus over r>=2:", q, min(margins))
    assert min(margins) >= 0
# For q>=17, 2^q >= (q^2+q+1)^2: true at 17 and the RHS grows by
# a factor <=(1+2/q)^2<2. Thus 2r<=q, and the two endpoint layers alone
# give d>=2q+1, hence >=2^(2q-2r)>=2^q>=|E| private sets.
assert 2**17 >= (17**2+17+1)**2 and 19**2 < 2*17**2

# Exhaust every normalized perfect difference basis for the remaining q,
# not just one field construction. Dilation handles every unit step.
for q in (2,3,4):
    n = q*q+q+1
    bases = [A for A in anchored_bases(n,q+1)
             if all((A & rot(A,t,n)).bit_count()==1 for t in range(1,n))]
    for r in range(1,n.bit_length()):
        R = (1 << r)-1
        windows = [rot(R,t,n) for t in range(n)]
        rows = []
        for A in bases:
            D = 0
            for j in range(r):
                D |= rot(A,j,n)
            E = {e for W in windows for e in submasks(W) if e & ~D}
            rows.append((private_count(D,n),len(E)))
        assert rows and all(p >= e for p,e in rows)
        print("small Singer q,r,#normalized bases,(private,exceptions) pairs:",
              q,r,len(bases),sorted(set(rows)), flush=True)
```
