```python
from math import gcd
from collections import Counter

def rotate(bits, r, n, mask):
    r %= n
    return ((bits << r) & mask) | (bits >> (n-r))

def starter(n):
    m = n//2
    mask = (1 << n)-1
    # Translate both coordinates so the singleton has parity class (0,0)
    # and the full fibre in that class has height 0. Its singleton competitor
    # then has height z even and nonzero. Full-fibre parities are (0,0,1,1);
    # heights are (0,g,b,b+d) with g,d odd and b even. Unit height scaling
    # normalizes g to gcd(g,n), without restricting b,d,z.
    phases = sum(1 << z for z in range(2,n,2))
    gs = Counter(gcd(u,n) for u in range(1,n,2))
    tested = need_single = 0
    spectra = Counter()
    for g, multiplicity in sorted(gs.items()):
        for d in range(1,n,2):
            # e is singleton occupancy; s is the number from the two
            # odd-horizontal fibres and must be even. Their separate counts
            # are s-j,j; the even-horizontal counts are n-s-e-i,i.
            ss = sorted(range(0,n+1,2), key=lambda s: abs(s-m))
            def pairmask(s,e):
                q = n-s-e
                if q < 0:
                    return 0
                lo,hi = max(0,q-m),min(q,m)
                I = 0
                for i in range(lo,hi+1):
                    I |= 1 << (g*i % n)
                J = 0
                for j in range(max(0,s-m),min(m,s)+1):
                    J |= rotate(I,d*j,n,mask)
                    if J == mask:
                        break
                return J
            rem = list(range(0,n,2))
            for s in ss:
                R = pairmask(s,0)
                rem = [b for b in rem if not (R >> ((-s*b)%n)) & 1]
                if not rem:
                    break
            tested += multiplicity*m
            need_single += multiplicity*len(rem)
            if rem:
                # Missing bits represent targets -z. Allowed z is even
                # nonzero, invariant as a set under negation.
                missing = {b:phases for b in rem}
                for s in ss:
                    R = pairmask(s,1)
                    for b in list(missing):
                        missing[b] &= ~rotate(R,s*b,n,mask)
                        if not missing[b]:
                            del missing[b]
                    if not missing:
                        break
                if missing:
                    b,T = next(iter(missing.items()))
                    z = (-(T & -T).bit_length()+1) % n
                    h = (0,g,b,(b+d)%n,z)
                    # Independent exact count of projected profiles by solving
                    # the height equation for the count i, using each allowed j.
                    totals = [0,0]
                    for e in (0,1):
                        for s in range(0,n-e+1,2):
                            q = n-e-s
                            lo,hi = max(0,q-m),min(m,q)
                            for j in range(max(0,s-m), min(m,s)+1):
                                v = -s*b-d*j-e*z
                                if v%g == 0:
                                    step = n//g
                                    first = lo + ((v//g-lo)%step)
                                    if first <= hi:
                                        totals[e] += 1+(hi-first)//step
                    assert totals == [0,0]
                    print("COUNTEREXAMPLE n,L,a,h,projected_profile_counts_by_e:",
                          n,(m,m,m,m,1),(0,0,1,1,0),h,totals,flush=True)
                    return None
                spectra[g] += multiplicity*len(rem)
    # Every feasible projected profile is exact: without singleton no two
    # full parity classes can cancel, and with singleton n-1 is not divisible
    # by m. Thus some full fibre is partial and W >= m-1.
    assert tested == m**3
    return tested,need_single,tested*(m-1)

primes = [2,3,5,7,11,13,17,19]
orders = sorted(set(range(4,102,2)) |
                {2*p*q for p in primes for q in primes if p<=q and 2*p*q<=450} |
                {2*q for q in (53,59,61,67,71,73,79,83,89,97,101,127,149,199)})
rows = []
for n in orders:
    r = starter(n)
    if r is None:
        break
    rows.append((n,*r))
    if n in (30,42,66,100,154,286,398,442) or n == orders[-1]:
        print("n,ordered_bases,bases_needing_singleton,ordered_extensions:",
              rows[-1],flush=True)
else:
    print("orders:",orders)
    print("totals bases,need_singleton,extensions:",*[sum(r[i] for r in rows) for i in (1,2,3)])
    print("counterexamples: 0")
```
