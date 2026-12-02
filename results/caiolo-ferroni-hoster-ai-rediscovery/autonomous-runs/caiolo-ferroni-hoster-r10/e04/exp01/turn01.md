```python
from itertools import product, permutations, combinations_with_replacement as cwr
from collections import defaultdict, Counter
from functools import lru_cache
from fractions import Fraction
from math import comb, prod
import numpy as np
import sympy as sp

# Pack a gamma polynomial by evaluation at T. Signed digits are decoded exactly.
# For fixed marked clones the chain expansion has at most
# (r+1)^(1 + number_of_marks + number_of_classes) terms: record each
# mark's arrival and each class's saturation step. Each product of the
# gamma polynomials of geometric sums has coefficient 1-norm <= 2^r.
# Even after summing over choices of marks from <=68 clones/class,
# 288 bits per digit suffice for both grids.
T = 1 << 288
def unpack(v, d):
    out = []
    for _ in range(d+1):
        a = (v + T//2) % T - T//2
        out.append(a)
        v = (v-a)//T
    assert v == 0
    return tuple(out)

def groups(length, size):
    full = (size, size)
    states = list(cwr([(a,k) for a in range(size) for k in range(a,size)] + [full], length))
    ids = {s:i for i,s in enumerate(states)}
    transitions, partial, met = [], [], []
    for s in states:
        partial.append(tuple(sorted((a for a,k in s if a<size), reverse=True)))
        met.append(all(a==k for a,k in s))
        opts = []
        for a,k in s:
            if a==size:
                opts.append([(full,1)])
            else:
                q = [((b,k),comb(k-a,b-a)) for b in range(a,k+1)]
                if a==k:
                    q.append((full,1))
                opts.append(q)
        acc = defaultdict(int)
        for z in product(*opts):
            dest = tuple(sorted(pair for pair,w in z))
            acc[ids[dest]] += prod(w for pair,w in z)
        transitions.append(tuple(acc.items()))
    indices = list(cwr(range(size),length))
    starts = [ids[tuple((0,k) for k in ks)] for ks in indices]
    return partial,met,transitions,indices,starts

@lru_cache(None)
def rank_if_flat(r, s, rows, cols):
    p,q = len(rows),len(cols)
    # Delete cells covered by saturated classes. Every nonempty subset
    # of remaining classes needs strict Hall slack, even after considering
    # the partial clones already present.
    for i in range(p+1):
        for j in range(q+1):
            if i+j and sum(rows[:i])+sum(cols[:j]) >= i*q+j*p-i*j:
                return -1
    return r*s-p*q+sum(rows)+sum(cols)

def marked_coefficients(r,s):
    R = r*s
    A,am,at,ak,ast = groups(r,s)
    B,bm,bt,bk,bst = groups(s,r)
    rank = [[rank_if_flat(r,s,a,b) for b in B] for a in A]
    buckets = [[] for _ in range(R+1)]
    for i,L in enumerate(rank):
        for j,q in enumerate(L):
            if q>=0:
                buckets[q].append((i,j))
    U = [1,1]
    for _ in range(2,R+1):
        U.append(U[-1]-T*U[-2])
    signed = [(-1)**z*u for z,u in enumerate(U)]
    h = [[0]*len(B) for _ in A]
    for q in reversed(range(R)):
        c = R-q
        for i,j in buckets[q]:
            acc = [0]*c
            for ii,w in at[i]:
                rr,hh = rank[ii],h[ii]
                for jj,v in bt[j]:
                    z = rr[jj]
                    if q<z<R and hh[jj]:
                        acc[z-q] += w*v*hh[jj]
            # V minus the single top term; a direct jump to the top is
            # permitted exactly when all designated marks have been seen.
            base = -signed[c-1]*(-1) if am[i] and bm[j] else 0
            h[i][j] = base - sum(signed[z]*acc[z] for z in range(1,c))
    out = [[h[i][j] for j in bst] for i in ast]
    print("grid",r,s,"marked flat states",sum(map(len,buckets)),
          "nonzero binomial coefficient orbits",sum(bool(v) for row in out for v in row),flush=True)
    return ak,bk,out

def orbit_matrix(keys, points, size, shift):
    orbits = [sorted(set(permutations(k))) for k in keys]
    def entry(p,k):
        if shift:
            return prod(comb(size,b-a) if b>=a else 0 for a,b in zip(p,k))
        return prod(comb(size+a,b) for a,b in zip(p,k))
    return np.array([[sum(entry(p,k) for k in orbit) for orbit in orbits] for p in points],
                    dtype=object)

def sign_at(g,v):
    a,b = -v.numerator,v.denominator
    return sum(c*a**i*b**(len(g)-1-i) for i,c in enumerate(g))

def numroots(g):
    roots = np.roots(list(reversed(g)))
    if any(abs(z.imag)>1e-8 or z.real>=0 for z in roots):
        return None
    return sorted(-float(z.real) for z in roots)

def sturm(g):
    t = sp.Symbol("t")
    p = sp.Poly.from_list(list(reversed(g)),t,domain=sp.QQ).sqf_part()
    chain = p.sturm()
    def variations(vals):
        sig = [sp.sign(v) for v in vals if v!=0]
        return sum(a!=b for a,b in zip(sig,sig[1:]))
    return (p.degree(),variations([f.LC()*(-1)**f.degree() for f in chain]),
            variations([f.eval(0) for f in chain]),variations([f.LC() for f in chain]))

def common_certificate(gs,d):
    nonzero = [g for g in gs if any(g)]
    if not nonzero or any(g[0]<=0 or g[-1]<=0 for g in nonzero):
        return None
    roots = [numroots(g) for g in nonzero]
    if any(z is None or len(z)!=d for z in roots):
        return None
    sep = [Fraction(0)]
    for j in range(d-1):
        lo,hi = max(z[j] for z in roots),min(z[j+1] for z in roots)
        if not lo<hi:
            return None
        for k in range(61):
            den = 1<<k
            n = int(lo*den)+1
            if n/den<hi:
                sep.append(Fraction(n,den))
                break
        else:
            return None
    mins = [min((-1)**i*sign_at(g,v) for g in nonzero) for i,v in enumerate(sep)]
    mins.append(min(g[-1] for g in nonzero))
    return (list(map(str,sep)),mins) if min(mins)>0 else None

def run(r,s):
    d = (r*s-1)//2
    ak,bk,c = marked_coefficients(r,s)
    C = np.array(c,dtype=object)
    offsets = (0,1,4,16,64)
    A,B = list(cwr(offsets,r)),list(cwr(offsets,s))
    def evaluate(A,B,shift=False):
        X = orbit_matrix(ak,A,s,shift)
        Y = orbit_matrix(bk,B,r,shift)
        return X@C@Y.T
    finite = evaluate(A,B)
    samples = [(a,b,unpack(finite[i,j],d)) for i,a in enumerate(A)
               for j,b in enumerate(B) if r!=s or i<=j]
    print("offset sample",len(samples),"finite common certificate (positive magnitudes; minima)",
          common_certificate([g for a,b,g in samples],d),flush=True)
    best = None
    for a,b,g in samples:
        roots = numroots(g)
        if roots is None or len(roots)!=d:
            print("needs Sturm:",a,b,g,sturm(g),flush=True)
            continue
        gap = min(y-x for x,y in zip(roots,roots[1:]))
        if best is None or gap<best[0]:
            best = (gap,a,b,g,roots)
    if best:
        gap,a,b,g,roots = best
        print("closest absolute gamma gap",gap,"row n",tuple(s+x for x in a),
              "col n",tuple(r+x for x in b),"ascending gamma",g,
              "negative root magnitudes",roots,"Sturm(deg,V-,V0,V+)",sturm(g),flush=True)
    shifted = evaluate(ak,bk,True)
    gs = [unpack(v,d) for row in shifted for v in row]
    print("shifted binomial basis:",len(gs),"orbits,",sum(any(g) for g in gs),
          "nonzero; all-offset common certificate",common_certificate(gs,d),flush=True)
    assert unpack(shifted[0,0],d)==samples[0][2]
    print("baseline gamma",samples[0][2],flush=True)

for grid in [(3,3),(3,4)]:
    run(*grid)
```
