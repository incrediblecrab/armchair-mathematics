```python
from itertools import product
from fractions import Fraction
from math import gcd, lcm
from collections import Counter
import numpy as np
from scipy.optimize import linprog

# Parametric fractional tile test, simultaneously for all k >= 2.
# Normalize by M=2k+1. h=1/M, vertex demand=(1-h)/2.
# An even path permits disagreement probability <= L/M; an odd path
# permits agreement probability <= L/M. d is exact outgoing disagreement.
# Test the two incoming path bounds separately: their feasible incoming
# disagreements are cuts of the SAME convex interval at fixed d and crosses.
edges = [(0,1),(0,2),(0,3),(1,2),(1,3)]
cycles = [(0,1,3),(0,2,4),(1,2,3,4)]
paths = [(1,2),(3,4),(1,0,4),(3,0,2)]
unit = np.eye(8, dtype=int)
one,h,d = unit[:3]
ell = unit[3:]
atoms = np.array(list(product(range(2),repeat=4)), dtype=int).T
A = np.vstack([np.ones(16,dtype=int), atoms, atoms[2]^atoms[3]])
diff = np.array([atoms[i]^atoms[j] for i,j in edges])

def primitive(q):
    g = gcd(*q)
    return tuple(int(t//g) for t in q)

def vertices(sign):
    # Homogeneous integer coordinates (denominator,h,d,lengths), with
    # every entry after the denominator expressed as a numerator.
    box = [h,one-5*h,d,one-h-d]
    for s,t in zip(sign,ell):
        box += [t-(2-s)*h, one-(1-s)*h-t]
    box = np.array(box)
    V = {}
    for H,D in [(0,1),(1,5)]:
        bounds = [(0,D-H)] + [((2-s)*H,D-(1-s)*H) for s in sign]
        for corner in product(*bounds):
            v = primitive((D,H,*corner))
            sl = box @ v
            assert np.all(sl >= 0)
            V[v] = sum(1<<int(i) for i in np.flatnonzero(sl==0))
    cuts = []
    for c in cycles:
        if sum(sign[i] for i in c)%2:
            cuts.append(sum(ell[i] for i in c)-one-2*h)
    for p in paths:
        odd = sum(sign[i] for i in p)%2
        cuts.append(sum(ell[i] for i in p)-(one-d if odd else d))
    # Exact halfspace clipping. An edge has precisely its two endpoints
    # tight on every facet common to the endpoints.
    for j,row in enumerate(cuts,len(box)):
        row = tuple(map(int,row))
        pts = list(V)
        inc = list(V.values())
        sl = [sum(a*b for a,b in zip(row,v)) for v in pts]
        pos = [i for i,t in enumerate(sl) if t>0]
        neg = [i for i,t in enumerate(sl) if t<0]
        W = {v: inc[i] | ((1<<j) if sl[i]==0 else 0)
             for i,v in enumerate(pts) if sl[i]>=0}
        if neg:
            allpts = (1<<len(pts))-1
            byfacet = [sum(1<<i for i,b in enumerate(inc) if b>>a&1)
                       for a in range(j)]
            for i in pos:
                for n in neg:
                    common = inc[i]&inc[n]
                    if common.bit_count()<6:
                        continue
                    mask, others = common, allpts ^ (1<<i) ^ (1<<n)
                    while mask and others:
                        b = mask&-mask
                        others &= byfacet[b.bit_length()-1]
                        mask -= b
                    if not others:
                        v = primitive(tuple(sl[i]*b-sl[n]*a
                                            for a,b in zip(pts[i],pts[n])))
                        W[v] = common | (1<<j)
        V = W
    return V

def orbit(s):
    es = {tuple(sorted(e)):v for e,v in zip(edges,s)}
    return {tuple(es[tuple(sorted((p[a],p[b])))] for a,b in edges)
            for i,j in product(range(2),repeat=2)
            for p in [(i,1-i,2+j,3-j)]}

def run():
    tested, expanded, failures = 0,0,0
    failed, levels = [], Counter()
    largest = 0
    for s in product(range(2),repeat=5):
        orb = orbit(s)
        if s != min(orb):
            continue
        B = diff ^ np.array(s)[:,None]
        vs = vertices(s)
        nb = 0
        for v in vs:
            D,H,out,*lengths = v
            levels[Fraction(H,D)] += len(orb)
            rhs = np.array([2*D]+[D-H]*4+[2*out])
            cap = 2*np.array(lengths)
            lp = linprog(np.zeros(16),A_ub=B,b_ub=cap,A_eq=A,b_eq=rhs,
                         bounds=(0,None),method="highs")
            if not lp.success:
                assert lp.status==2, lp.message
                if len(failed)<10:
                    failed.append((s,v))
                nb += 1
                continue
            # Solver proposes masses; accept only after exact integer checks.
            x = [Fraction(float(t)).limit_denominator(10000) for t in lp.x]
            q = lcm(*(t.denominator for t in x))
            z = np.array([int(t*q) for t in x], dtype=np.int64)
            assert min(z)>=0 and np.array_equal(A@z,rhs*q) and np.all(B@z<=cap*q)
            largest = max(largest,2*D*q)
        tested += len(vs)
        expanded += len(vs)*len(orb)
        failures += nb*len(orb)
        print("signs, orbit, exact corners, missing:",s,len(orb),len(vs),nb,flush=True)
    print("Corners tested / incl symmetry / missing:",tested,expanded,failures)
    print("Corner h histogram:",sorted(levels.items()))
    print("Largest verified corner palette denominator:",largest)
    print("First missing (parities, homogeneous parameters):",failed)
run()
```
