```python
from collections import Counter, defaultdict
import numpy as np
import sympy as sp

# Screen the missing small-order catalogue without assuming its entries are
# available. A union in a rank-r scheme has at most r-1 nonzero distances:
# the support of every adjacency power is a union of basic relations.
# Thus every possible survivor at ranks 6..12 has 5 <= d <= 11.
# Enumerate a SUPERSET of its possible intersection arrays; a negative
# result then covers even non-Schurian schemes and unlisted realizations.

x = sp.Symbol("x")
X = sp.Poly(x, x, domain=sp.QQ)
ONE = sp.Poly(1, x, domain=sp.QQ)

def arrays(vmin, vmax):
    for d in range(5, 12):
        # The closed neighborhoods at positions 0,3,6,... on a geodesic
        # are disjoint. Valency 1 cannot give diameter >=5.
        for k in range(2, vmax // (d//3 + 1)):
            def extend(b, c, sizes, used):
                i, ni = len(c)-1, sizes[-1]
                if i == d:
                    ai = k-c[i]
                    if used >= vmin and ai < ni and ni*ai % 2 == 0:
                        yield b+(0,), c, sizes
                    return
                # b is nonincreasing, c nondecreasing. Also b_h >= c_j
                # for h+j<=d: a step toward one end of a geodesic moves
                # away from its other end when taken at their junction.
                for bi in range(max(1, c[min(i, d-i)]), min(b[-1], k-c[i])+1):
                    ai = k-bi-c[i]
                    if ai >= ni or ni*ai % 2:
                        continue
                    bb = b+(bi,)
                    for cj in range(c[i], min(ni, bb[min(i, d-i-1)])+1):
                        nj, rem = divmod(ni*bi, cj)
                        if rem:
                            continue
                        j = i+1
                        # Sizes do not decrease up to ceil(d/2), since
                        # b_h >= c_{h+1} whenever 2h+1 <= d.
                        rising = max(0, (d+1)//2-j)
                        newused = used+nj
                        if newused + rising*nj + (d-j-rising) > vmax:
                            continue
                        yield from extend(bb, c+(cj,), sizes+(nj,), newused)
            yield from extend((k,), (0,1), (1,k), k+1)

def intersection_test(b, c, sizes):
    d, k = len(b)-1, b[0]
    a = [k-i-j for i,j in zip(b,c)]
    T = np.diag(a) + np.diag(b[:-1],1) + np.diag(c[1:],-1)
    prev, cur = np.eye(d+1,dtype=np.int64), T
    cap = np.asarray(sizes)
    for i in range(1,d):
        v = T @ cur - a[i]*cur - b[i-1]*prev
        den = c[i+1]
        # The (h,l) entry counts distance-(i+1) neighbors of a
        # vertex in shell h that belong to shell l.
        if (v<0).any() or (v>den*cap).any() or (v%den).any():
            return False
        prev, cur = cur, v//den
    return True

def spectral(b, c, sizes):
    d, k, n = len(b)-1, b[0], sum(sizes)
    a = [k-i-j for i,j in zip(b,c)]
    def continuant(start):
        p, q = ONE, X-a[start]
        for j in range(start+1,d+1):
            p, q = q, (X-a[j])*q-b[j-1]*c[j]*p
        return q
    chi, tail = continuant(0), continuant(1)
    # The base diagonal entry of (xI-A)^(-1) is tail/chi by the
    # equitable layer quotient. In a DR graph all diagonal entries
    # agree, so the trace is n*tail/chi. Its residue at a root theta
    # is the multiplicity, necessarily a positive rational integer.
    factors = chi.factor_list()[1]
    total = 0
    for f, exp in factors:
        assert exp == 1
        num = (n*tail).rem(f)
        den = chi.diff().rem(f)
        assert not den.is_zero
        m = num.LC()/den.LC()
        if not (m.is_Integer and m>0 and num==m*den):
            return None
        total += int(m)*f.degree()
    assert total == n

    iso = chi.intervals(eps=sp.Rational(1,10**8))
    assert len(iso)==d+1 and all(m==1 for _,m in iso)
    lo, hi = iso[-2][0]
    if lo==hi:
        f1, = [f for f,_ in factors if f.eval(lo)==0]
    else:
        f1, = [f for f,_ in factors if f.count_roots(lo,hi)]
    u = [ONE, X.mul_ground(sp.Rational(1,k))]
    for j in range(1,d):
        u.append(((X-a[j])*u[-1]-c[j]*u[-2]).mul_ground(sp.Rational(1,b[j])))
    def compare(i,j):
        p = (i*i*(ONE-u[j])-j*j*(ONE-u[i])).rem(f1)
        if p.is_zero: return 0
        if p.degree()==0 or lo==hi: return int(sp.sign(p.eval(lo)))
        l,h = lo,hi
        while True:
            low=high=0
            for z in p.all_coeffs():
                v = low*l,low*h,high*l,high*h
                low,high = min(v)+z,max(v)+z
            if low>0: return 1
            if high<0: return -1
            l,h = f1.refine_root(l,h,eps=(h-l)/8)
    signs = [(i,compare(i,d-1),compare(i,d)) for i in range(d//2+1,d-1)]
    return f1.as_expr(), (lo,hi), signs, compare(d-1,d)

def run(vmin,vmax):
    C, outcomes, winners = Counter(), Counter(), Counter()
    kept = []
    for b,c,sizes in arrays(vmin,vmax):
        C["balance_and_local_bounds"] += 1
        if not intersection_test(b,c,sizes): continue
        C["integral_bounded_intersections"] += 1
        res = spectral(b,c,sizes)
        if res is None: continue
        C["integral_multiplicities"] += 1
        f,box,signs,ends = res
        d,k,n = len(b)-1,b[0],sum(sizes)
        kept.append((n,d,k,b[:-1],c[1:],f,box,signs,ends))
        outcomes.update((s,t) for _,s,t in signs)
        winners[ends] += 1
        if any(s==t==1 for _,s,t in signs):
            print("FORMAL WIN ONLY; realization still required:",kept[-1],flush=True)
    print("ORDER RANGE",vmin,vmax,"array sieve",dict(C),
          "interior sign pairs",dict(outcomes),"sign D(d-1,d)",dict(winners),flush=True)
    print("Valency-two survivors (orders):",sorted(q[0] for q in kept if q[2]==2))
    print("Noncycle survivors (order,diameter,valency):",
          sorted((n,d,k) for n,d,k,*_ in kept if k>2))
    for q in sorted(kept):
        if q[2]>2 and (vmax<=38 or q[-1]>=0 or any(s>=0 or t>=0 for _,s,t in q[-2])):
            print("Surviving array, theta1 factor and isolation, interior and endpoint signs:",q)
    return kept

small = run(6,38)
# Independent positive controls for the sieve: C_10, the dodecahedron,
# the Desargues graph and the 5-cube must not have been pruned.
keys = {(q[3],q[4]) for q in small}
assert {
    ((2,1,1,1,1),(1,1,1,1,2)),
    ((3,2,1,1,1),(1,1,1,2,3)),
    ((3,2,2,1,1),(1,1,2,2,3)),
    ((5,4,3,2,1),(1,2,3,4,5))
} <= keys
medium = run(39,64)
```
