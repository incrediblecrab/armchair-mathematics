```python
from collections import Counter, defaultdict
from functools import cache
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb

# Keep the same pair-rank assignments. Treat the two clone surpluses as
# variables, so that a common-cut test need not stop at surplus 2.
edges = tuple(combinations(range(4), 2))

def assignments(k):
    maps = [tuple(edges.index(tuple(sorted((p[i], p[j])))) for i,j in edges)
            for p in permutations(range(4)) if set(p[:2]) == {0,1}]
    out = set()
    for seq in combinations_with_replacement(range(6), k):
        n = tuple(seq.count(i) for i in range(6))
        out.add(max(tuple(n[i] for i in m) for m in maps))
    return sorted(out, reverse=True)

@cache
def times_ones(f, gap):
    out = [0]*(len(f)+gap+1)
    for i,x in enumerate(f):
        out[i] += x
        out[i+gap+1] -= x
    for i in range(1,len(out)-1):
        out[i] += out[i-1]
    return tuple(out[:-1])

boolean = [(1,)]
for r in range(1,13):
    terms = [times_ones(f,r-i) for i,f in enumerate(boolean)]
    boolean.append(tuple(sum((-1)**(r-i+1)*comb(r,i)*u[j]
                             for i,u in enumerate(terms)) for j in range(r+1)))

def gamma(h):
    R = len(h)-1
    assert h == h[::-1]
    a = list(h)
    g = []
    for i in range(R//2+1):
        g.append(a[i])
        for j in range(R-2*i+1):
            a[i+j] -= g[-1]*comb(R-2*i,j)
    assert not any(a)
    return tuple(g)

def newton_table(k,n):
    c,r = 2*k,4*k
    top = (c,)*4
    profiles = list(product(range(c+1),repeat=4))
    # Coordinate c denotes the entire block, whatever its actual size.
    # A non-full subset containing >= c elements of a block cannot be flat.
    rank = {v:min(sum(v),r,min(3*k+z+sum(v)-v[i]-v[j]
                                for (i,j),z in zip(edges,n))) for v in profiles}
    F = {}
    for v in profiles:
        j = rank[v]
        if any(rank[v[:i]+(v[i]+1,)+v[i+1:]] == j
               for i in range(4) if v[i]<c):
            continue
        if sum(v)==j and max(v[:2])<c:
            F[v] = (j,{(0,0):boolean[j]})
            continue
        grouped = Counter()
        for u in product(*(range(y+1) for y in v)):
            if u not in F:
                continue
            h,terms = F[u]
            m,p,q = 1,0,0
            for i,(y,z) in enumerate(zip(v,u)):
                if i<2 and y==c and z<c:
                    if i==0: p=z
                    else: q=z
                else:
                    m *= comb(y,z)
            # If a variable block is first completed at this transition,
            # its multiplicity is binom(c+s_i,u_i); the subinterval has no
            # dependence on s_i. Already-full blocks contribute factor 1.
            for (a,b),f in terms.items():
                assert (not p or not a) and (not q or not b)
                grouped[a+p,b+q,h,f] += m
        end = v==top
        acc = defaultdict(lambda:[0]*(j+1-int(end)))
        for (a,b,h,f),m in grouped.items():
            gap = j-h
            assert gap>0
            # At the top, Prop. 4.7 cancels x^gap from the Prop. 4.6 factor.
            u = times_ones(f,gap-int(end))
            w = m if gap%2 else -m
            row = acc[a,b]
            for i,x in enumerate(u):
                row[i] += w*x
        F[v] = (j,{key:tuple(row) for key,row in acc.items()})
    bg = {key:gamma(h) for key,h in F[top][1].items()}
    # Vandermonde changes binom(c+s_i,p) to the nonnegative basis binom(s_i,a).
    return {(a,b):tuple(sum(comb(c,p-a)*comb(c,q-b)*g[i]
                            for (p,q),g in bg.items() if p>=a and q>=b)
                        for i in range(r//2))
            for a,b in product(range(c), repeat=2)}

def at(N,x,y):
    return tuple(sum(comb(x,a)*comb(y,b)*g[i] for (a,b),g in N.items()
                     if a<=x and b<=y) for i in range(len(N[0,0])))

def cleared(g,q):
    a,b=q.numerator,q.denominator
    return sum(v*(-a)**i*b**(len(g)-1-i) for i,v in enumerate(g))

references = {
    2:(44441,6363266,57391607,55985221),
    3:(12591432,31809663665,2489733826016,30275873309191,76781998549652,32211429407161)
}
for k in (2,3):
    ns = assignments(k)
    polys, fixed = [], set()
    for n in ns:
        N = newton_table(k,n)
        if n[0]==k:
            assert at(N,2,2)==references[k]
        fixed.update(at(N,x,y) for x,y in product((0,2),repeat=2))
        polys.extend((n,a,b,g) for (a,b),g in N.items())
    print("k, assignments, original distinct G, Newton rows, zero rows:",
          k,len(ns),len(fixed),len(polys),sum(not any(row[3]) for row in polys))
    nonzero = [g for n,a,b,g in polys if any(g)]
    print("minima at constant and leading coefficients:",
          min(g[0] for g in nonzero),min(g[-1] for g in nonzero))
    cuts = ([Fraction(1,25),Fraction(1,3)] if k==2 else
            [Fraction(1,250),Fraction(1,25),Fraction(1,6),Fraction(1)])
    margins = [min((-1)**i*cleared(g,q) for g in nonzero) for i,q in enumerate(cuts,1)]
    print("q cuts, minimum signed cleared Newton coefficients:",list(map(str,cuts)),margins)
    if min(margins)<=0:
        print("failing rows:",[(i,n,a,b) for i,q in enumerate(cuts,1)
                                for n,a,b,g in polys if any(g) and (-1)**i*cleared(g,q)<=0][:8])
    print("END",k,flush=True)
```
