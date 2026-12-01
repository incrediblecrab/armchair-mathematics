```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, prod
from fractions import Fraction
import numpy as np

edges = tuple(combinations(range(4), 2))
zero = (0, 0, 0, 0)

def assignments(k):
    maps = [tuple(edges.index(tuple(sorted((p[i], p[j])))) for i,j in edges)
            for p in permutations(range(4))]
    out = set()
    for seq in combinations_with_replacement(range(6), k):
        n = tuple(seq.count(i) for i in range(6))
        out.add(max(tuple(n[i] for i in m) for m in maps))
    return sorted(out, reverse=True)

@cache
def extend(f, gap):
    v = [0]*(len(f)+gap+1)
    for i,x in enumerate(f):
        v[i] += x
        v[i+gap+1] -= x
    for i in range(1,len(v)-1):
        v[i] += v[i-1]
    return tuple(v[:-1])

boolean = [(1,)]
for r in range(1,13):
    p = [extend(boolean[i],r-i) for i in range(r)]
    boolean.append(tuple(sum((-1)**(r-i+1)*comb(r,i)*p[i][j]
                             for i in range(r)) for j in range(r+1)))

def gamma(h):
    R = len(h)-1
    assert h == h[::-1]
    z = h.copy()
    g = []
    for i in range(R//2+1):
        g.append(z[i])
        for j in range(R-2*i+1):
            z[i+j] -= g[-1]*comb(R-2*i,j)
    assert not any(z)
    return g

def symbolic(k,n):
    c,r = 2*k,4*k
    top = (c,)*4
    profiles = list(product(range(c+1),repeat=4))
    # v_i=c denotes the full block. Its extra elements never raise rank.
    rank = {v:min(sum(v),r,min(3*k+n[e]+sum(v)-v[i]-v[j]
                                for e,(i,j) in enumerate(edges))) for v in profiles}
    F = {}
    for v in profiles:
        j = rank[v]
        if any(rank[v[:i]+(v[i]+1,)+v[i+1:]]==j for i in range(4) if v[i]<c):
            continue
        if sum(v)==j and max(v)<c:
            F[v] = (j,{zero:boolean[j]})
            continue
        grouped = Counter()
        for u in product(*(range(y+1) for y in v)):
            if u not in F:
                continue
            h,terms = F[u]
            # At first block completion record binom(c+s_i,u_i).
            beta = tuple(z if y==c and z<c else 0 for y,z in zip(v,u))
            m = prod(comb(y,z) for y,z in zip(v,u) if y<c)
            for alpha,f in terms.items():
                assert not any(a*b for a,b in zip(alpha,beta))
                ix = tuple(a+b for a,b in zip(alpha,beta))
                grouped[ix,h,f] += m
        end = int(v==top)
        acc = defaultdict(lambda:[0]*(j+1-end))
        for (ix,h,f),m in grouped.items():
            gap = j-h
            assert gap>0
            w = m if gap%2 else -m
            for i,z in enumerate(extend(f,gap-end)):
                acc[ix][i] += w*z
        if not end:
            F[v] = (j,{ix:tuple(f) for ix,f in acc.items()})
        else:
            N = np.zeros((c,c,c,c,r//2),dtype=object)
            for ix,h in acc.items():
                N[ix] = gamma(h)
            # Vandermonde, one coordinate at a time: coefficients in
            # prod_i binom(s_i,alpha_i) for four independent surpluses.
            for axis in range(4):
                M = np.moveaxis(N,axis,0)
                V = np.zeros_like(M)
                for a in range(c):
                    for p in range(a,c):
                        V[a] += comb(c,p-a)*M[p]
                N = np.moveaxis(V,0,axis)
            return N
    raise AssertionError("missing top")

def value(N,s):
    A = N
    for x in s:
        A = sum(comb(x,i)*A[i] for i in range(min(x+1,A.shape[0])))
    return tuple(A)

def clear(g,q):
    a,b=q.numerator,q.denominator
    return sum(z*(-a)**i*b**(len(g)-1-i) for i,z in enumerate(g))

def H(g):
    r=2*len(g)
    return tuple(sum(z*comb(r-1-2*i,j-i) for i,z in enumerate(g)
                     if 0<=j-i<=r-1-2*i) for j in range(r))

for k in (2,3):
    cuts = ([Fraction(1,25),Fraction(1,3)] if k==2 else
            [Fraction(1,250),Fraction(1,25),Fraction(1,6),Fraction(1)])
    distinct = set()
    active = Counter()
    seen = set()
    ns = assignments(k)
    total = 0
    witnesses = {}
    for n in ns:
        N = symbolic(k,n)
        for mask in product((0,2),repeat=4):
            if sum(mask)<=4:
                seen.add(value(N,mask))
        for ix in product(range(2*k),repeat=4):
            g = tuple(N[ix])
            total += 1
            if any(g):
                distinct.add(g)
                active[sum(a>0 for a in ix)] += 1
                witnesses.setdefault(g,(n,ix))
            elif ix==zero:
                raise AssertionError("zero base case")
        if n[0]==k:
            for s in (zero,(2,2,0,0)):
                print("example k,n,s,H half (ascending through midpoint):",k,n,s,H(value(N,s))[:2*k])
    assert len(seen)=={2:14,3:27}[k]
    print("k, S4-orbits, number of rows, nonzero rows by support, distinct nonzero rows:",
          k,len(ns),total,sorted(active.items()),len(distinct))
    print("min constant, min leading:",min(g[0] for g in distinct),min(g[-1] for g in distinct))
    for j,q in enumerate(cuts,1):
        val,g = min(((-1)**j*clear(g,q),g) for g in distinct)
        print("q, min signed cleared, witness n and Newton index:", q,val,witnesses[g])
    print("END",k,flush=True)
```
