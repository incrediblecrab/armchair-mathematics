```python
from itertools import product, combinations
from functools import lru_cache, reduce
from math import comb, gcd, prod
from fractions import Fraction

def add(D, key, p, w=1):
    if key not in D:
        D[key] = [w*v for v in p]
    else:
        row = D[key]
        assert len(row) == len(p)
        for j,v in enumerate(p):
            row[j] += w*v

@lru_cache(None)
def band(p,h):
    # Multiply by 1+x+...+x^h.
    q = [0]+list(p)
    for i in range(1,len(q)):
        q[i] += q[i-1]
    return tuple(q[min(k+1,len(p))]-q[max(0,k-h)]
                 for k in range(len(p)+h))

def gamma_table(r,c):
    # Coefficients in the independent variables binom(n_i-c,e_i).
    h = r-1
    exceptional = [p for p in combinations(range(4),2) if p != (2,3)]
    def invsign(d):
        return 1 if d%2 else -1

    # F* for Boolean lower intervals, via Proposition 4.6.
    B = [(1,)]
    for s in range(1,h+1):
        row = {}
        for j in range(s):
            add(row,0,band(B[j],s-j),invsign(s-j)*comb(s,j))
        B.append(tuple(row[0]))

    # F* for U_{c,n} plus u coloops, in the basis binom(n,j).
    U = []
    for u in range(h-c+1):
        row = {}
        for q in range(u+1):
            for j in range(c):
                d = c+u-q-j
                add(row,j,band(B[q+j],d),invsign(d)*comb(u,q))
            if q<u:
                for j,p in U[q].items():
                    add(row,j,band(p,u-q),invsign(u-q)*comb(u,q))
        U.append({j:tuple(p) for j,p in row.items()})

    def regular_terms(a):
        if c not in a:
            yield a,B[sum(a)]
        else:
            assert a.count(c)==1
            i = a.index(c)
            for j,p in U[sum(a)-c].items():
                yield a[:i]+(j,)+a[i+1:],p

    # Restriction to one exceptional hyperplane is the rank-h truncation
    # of U_{c,n_i} + U_{c,n_j}. Its proper flats have capped sum < h.
    Q = {}
    for a in product(range(c+1),repeat=2):
        d = h-sum(a)
        if d>0:
            for e,p in regular_terms(a):
                add(Q,e,band(p,d),invsign(d))

    # Eliminate F*_top between Props. 4.6 and 4.7: each proper flat
    # contributes (-1)^(d+1) (1+...+x^(d-1)) F*_[0,flat].
    H = {}
    for a in product(range(c+1),repeat=4):
        s = sum(a)
        if s>h or (s==h and any(all(a[i]==0 for i in range(4) if i not in pair)
                                for pair in exceptional)):
            continue
        d = r-s
        for e,p in regular_terms(a):
            add(H,e,band(p,d-1),invsign(d))
    for i,j in exceptional:
        for (u,v),p in Q.items():
            e = [0]*4
            e[i],e[j] = u,v
            add(H,tuple(e),p)

    G = {}
    for e,p in H.items():
        assert len(p)==r and p==p[::-1]
        g = []
        for j in range(h//2+1):
            g.append(p[j]-sum(v*comb(h-2*i,j-i) for i,v in enumerate(g)))
        G[e]=g

    # Vandermonde: binom(n,e) = sum_v binom(c,e-v) binom(n-c,v).
    for i in range(4):
        T = {}
        for e,p in G.items():
            for v in range(e[i]+1):
                add(T,e[:i]+(v,)+e[i+1:],p,comb(c,e[i]-v))
        G=T
    return {e:tuple(p) for e,p in G.items() if any(p)}

def prove(r,c):
    G = gamma_table(r,c)
    base = G[(0,)*4]
    known = {6:(457,15581,30162),7:(4970,356292,1627364,472582)}
    if r in known:
        assert base==known[r]
    d = len(base)-1
    primitive = {tuple(v//k for v in p) for p in G.values()
                 for k in [reduce(gcd,p)]}
    print("rank/cap",r,c,"terms",len(G),"distinct primitive rows",len(primitive),
          "base",base,flush=True)
    endpoints = min(p[0] for p in primitive)>=0 and min(p[-1] for p in primitive)>=0
    assert base[0]>0 and base[-1]>0
    if not endpoints:
        print("endpoint coefficient test inconclusive")
        return
    # At each separator every Newton basis coefficient must have the
    # required weak sign; the constant basis coefficient must be strict.
    for resolution in (1,8,64):
        grid = sorted({Fraction(j,resolution)*Fraction(2)**k
                       for j in range(resolution,2*resolution)
                       for k in range(-2*r,2*r+1)})
        nodes = []
        for v in grid:
            if len(nodes)==d-1:
                break
            sign = (-1)**(len(nodes)+1)
            w = [sign*(-v.numerator)**j*v.denominator**(d-j) for j in range(d+1)]
            if sum(a*b for a,b in zip(w,base))<=0:
                continue
            if all(sum(a*b for a,b in zip(w,p))>=0 for p in primitive):
                nodes.append(-v)
        if len(nodes)==d-1:
            print("all four sizes independently >= cap: strict alternating signs at",
                  ["0"]+list(map(str,nodes))+["-infinity"],flush=True)
            return
    print("common-separator test inconclusive; last partial sequence:",nodes,flush=True)

for r,c in [(6,3),(7,4),(8,4),(10,5),(12,6),(14,7),(16,8),(18,9),(20,10)]:
    prove(r,c)
    band.cache_clear()
```
