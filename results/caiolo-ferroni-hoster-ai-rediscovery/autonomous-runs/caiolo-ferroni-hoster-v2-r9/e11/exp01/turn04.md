```python
from itertools import product
from math import comb
from fractions import Fraction
import sympy as S

def intrinsic(q, A, B, k, ranks):
    m = len(A[0])
    assert not set(A).intersection(B)
    cols = [(1, *a, *v) for a in A for v in product(range(q), repeat=k)]
    cols += [(1, *b, *([0]*k)) for b in B]
    n = m+1+k
    # Encode each actual column by the set of projective hyperplanes containing it.
    normals = [v for v in product(range(q), repeat=n)
               if next((a for a in v if a), 0) == 1]
    incid = [sum(1 << j for j,v in enumerate(normals)
                 if sum(a*b for a,b in zip(v,c)) % q == 0) for c in cols]
    bottom = (1 << len(normals))-1
    top = bottom
    for z in incid:
        top &= z
    assert top == 0
    levels = [{bottom}]
    for f in range(1, max(ranks)):
        levels.append({z & c for z in levels[-1] for c in incid if z & c != z})
        assert levels[-1] and not any(levels[-1].intersection(old) for old in levels[:-1])
    out = {}
    x = S.Symbol("x")
    for r in ranks:
        layers = levels[:r]+[{top}]
        flat = [z for layer in layers for z in sorted(layer)]
        rank = [i for i,layer in enumerate(layers) for _ in layer]
        assert len(flat) == len(set(flat))
        mu, H = [{0:1}], [(1,)]
        for t in range(1,len(flat)):
            v = flat[t]
            acc = {}
            for w in range(t):
                if rank[w] >= rank[t] or flat[w] & v != v:
                    continue
                for s,c in mu[w].items():
                    if s not in acc:
                        acc[s] = [0]*(rank[t]-rank[s])
                    acc[s][rank[w]-rank[s]] += c
            mt, ht = {t:1}, [0]*rank[t]
            for s,p in acc.items():
                # p contains the coefficients of chi^rev_st below its top degree.
                # Its final coefficient is mu_st; division by x-1 gives negative
                # partial sums. Apply the sign twist before the H convolution.
                mt[s] = -sum(p)
                sign = (-1)**(len(p)+1)
                partial = 0
                for i,c in enumerate(p):
                    partial += c
                    for j,a in enumerate(H[s]):
                        ht[i+j] += sign*partial*a
            assert ht == ht[::-1] and ht[0] == (-1)**rank[t]*mt[0]
            mu.append(mt)
            H.append(tuple(ht))
        hp = H[-1]
        g = []
        for i in range((r-1)//2+1):
            g.append(hp[i]-sum(c*comb(r-1-2*j,i-j) for j,c in enumerate(g)))
        poly = S.Poly.from_list(list(reversed(hp)),x)
        sq = poly.sqf_part()
        cert = int(sq.degree()), int(sq.count_roots(-S.oo,0))
        out[r] = tuple(g)
        print("columns",len(cols),"q,k,r",q,k,r,"flat counts",tuple(map(len,layers)),
              "H* ascending",hp,"gamma",tuple(g),"H* square-free degree, negative roots",
              cert,flush=True)
        if cert[0] != cert[1]:
            print("CANDIDATE A,B",A,B,flush=True)
    return out

A = [(0,0),(1,0),(0,1)]
for b,expected in [((2,0),(2288,13145,3285)),((1,1),(2496,13949,3523))]:
    assert intrinsic(3,A,[b],2,[5])[5] == expected
for q,m,k,bound in [(2,3,1,Fraction(3530641,870660)),
                     (3,2,2,Fraction(5430068721,1709393920))]:
    a,b,c = intrinsic(q,list(product(range(q),repeat=m)),[],k,[5])[5]
    assert Fraction(b*b,4*a*c) == bound
A = [(0,0,0)]
B = [p for p in product(range(2),repeat=3) if p not in A]
intrinsic(2,A,B,3,[5,6,7])
```
