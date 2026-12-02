```python
from math import comb, gcd
from functools import cache, reduce
from itertools import groupby
import sympy as sp

@cache
def euler(j):
    if j <= 1:
        return (1,)
    p = euler(j-1)
    return tuple((i+1)*(p[i] if i < len(p) else 0)
                 + (j-i)*(p[i-1] if i else 0) for i in range(j))

def uniform_gamma(r, n):
    d = r-1
    h = [comb(n-1,d)] + [0]*d
    for j in range(r-1):
        w = comb(n,j)*comb(n-j-1,d-j)
        for i,a in enumerate(euler(j)):
            for k in range(1,r-j):
                h[i+k] += w*a
    assert h == h[::-1]
    g = []
    for i in range(d//2+1):
        g.append(h[i]-sum(a*comb(d-2*j,i-j) for j,a in enumerate(g)))
    return g[::-1]  # descending powers

def primitive(p):
    p = list(p)
    k = next((i for i,a in enumerate(p) if a),len(p))
    p = p[k:]
    if not p:
        return []
    c = reduce(gcd,p,0)
    return [a//c for a in p]

def negrem(a,b):
    # Every scaling in this Euclidean division is positive, as required by Sturm.
    while len(a) >= len(b):
        lc = abs(b[0])
        v = a[0] if b[0] > 0 else -a[0]
        a = primitive([lc*x-(v*b[i] if i < len(b) else 0)
                       for i,x in enumerate(a)][1:])
    return [-x for x in a]

def chain(a,b):
    a,b = primitive(a),primitive(b)
    seq = [a]
    while b:
        seq.append(b)
        if len(b) == 1:
            break
        a,b = b,negrem(a,b)
    return seq

def variations(values):
    signs = [a > 0 for a in values if a]
    return sum(a != b for a,b in zip(signs,signs[1:]))

def index(seq):
    return (variations(p[0]*(-1)**(len(p)-1) for p in seq)
            - variations(p[-1] for p in seq))

def negative_roots(p):
    p = primitive(p)
    assert p[-1] != 0
    seq = chain(p,[a*(len(p)-1-i) for i,a in enumerate(p[:-1])])
    if len(seq[-1]) != 1:
        t = sp.Symbol('t')
        f = sp.Poly.from_list(p,t,domain=sp.ZZ).sqf_part()
        return negative_roots([int(v) for v in f.all_coeffs()])
    return index(seq),len(p)-1

def search():
    checked = cleared = sampled = 0
    missing = []
    for r in range(7,29):
        totals = [0,0]
        for q in list(sp.primerange(r,150))+[257,1009]:
            q = int(q)
            M = q**(r-1)
            f,g = uniform_gamma(r,q*q),uniform_gamma(r,q)
            d = len(f)-1
            def pencil(m):
                return [a-m*b for a,b in zip(f,g)]
            for m in (1,M):
                h = pencil(m)
                assert min(h) > 0
                ct,sd = negative_roots(h)
                if ct != sd:
                    print("COUNTEREXAMPLE r,q,m,gamma(desc),negative count,squarefree degree:",
                          r,q,m,h,ct,sd)
                    return
            # At the roots of f, the Cauchy index of g/f sums the signs of
            # its residues. Absolute index d certifies strict interlacing,
            # hence reality for the entire pencil, not just the two endpoints.
            idx = index(chain(f,g))
            totals[0] += 1
            checked += 1
            if abs(idx) == d:
                totals[1] += 1
                cleared += 1
            else:
                missing.append((r,q,idx,d))
                for m in sorted({M//2,M//4,3*M//4,M-M//q,M-1}):
                    h = pencil(m)
                    ct,sd = negative_roots(h)
                    sampled += 1
                    if ct != sd:
                        print("COUNTEREXAMPLE r,q,m,gamma(desc),negative count,squarefree degree:",
                              r,q,m,h,ct,sd)
                        return
            if (r,q) in ((7,7),(9,11),(12,13)):
                print("sample r,q,m,gamma(desc),Sturm negative/sqf degree,index:",
                      r,q,M,pencil(M),negative_roots(pencil(M)),idx)
        print("r, pairs, entire m ranges certified:",r,*totals,flush=True)
    print("total pairs, entire ranges, extra interior samples:",checked,cleared,sampled)
    print("first pairs lacking a full-pencil certificate:",missing[:12])

search()
```
