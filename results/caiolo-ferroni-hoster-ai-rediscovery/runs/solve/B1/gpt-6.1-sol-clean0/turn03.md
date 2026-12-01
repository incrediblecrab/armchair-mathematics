```python
from itertools import combinations_with_replacement
from functools import lru_cache

@lru_cache(None)
def weak_ranks(r, k):
    return tuple(combinations_with_replacement(range(r+1), k))

def flag_weight(a, seq, r):
    mask = 0
    for s in seq:
        if 0 < s < r:
            mask |= 1 << (s-1)
    return a[mask]

def product_flags_two(a, b, R, coloop=False):
    ra = (len(a)-1).bit_length()+1
    rb = (len(b)-1).bit_length()+1
    out = []
    for mask in range(1 << (R-1)):
        S = tuple(i+1 for i in range(R-1) if mask >> i & 1)
        k = len(S)
        total = 0
        for u in weak_ranks(ra, k):
            au = flag_weight(a,u,ra)
            for cut in (range(k+1) if coloop else [k]):
                v = tuple(S[j]-u[j]-(j >= cut) for j in range(k))
                if any(t < 0 or t > rb for t in v):
                    continue
                if any(v[j] > v[j+1] for j in range(k-1)):
                    continue
                total += au*flag_weight(b,v,rb)
        out.append(total)
    return out

def dual_from_flags(a, R):
    beta = list(a)
    for i in range(R-1):
        for m in range(1 << (R-1)):
            if m >> i & 1:
                beta[m] -= beta[m ^ (1 << i)]
    g = [0]*((R-1)//2+1)
    full = (1 << (R-1))-1
    for m in range(1 << max(R-2,0)):
        if not (m & (m << 1)):
            g[m.bit_count()] += beta[full ^ m]
    G = sp.Poly(sum(v*x**i for i,v in enumerate(g)),x)
    P = sp.Poly(sum(v*x**i*(1+x)**(R-1-2*i) for i,v in enumerate(g)),x)
    return g,G,P

found = False
for q in [3,5,11,37,47,81,97,512,10007]:
    a = affine_flags(q,(q*q+1)//2)
    for coloop in [False,True]:
        for R in range(5,9+int(coloop)):
            flags = product_flags_two(a,a,R,coloop)
            g,G,P = dual_from_flags(flags,R)
            nonreal = G.count_roots(-sp.oo,sp.oo) < G.degree()
            print("q",q,"coloop",coloop,"rank",R,
                  "gamma degree",G.degree(),"nonreal",nonreal,flush=True)
            if nonreal:
                print("EXACT POLYNOMIAL",P.as_expr())
                print("GAMMA",g)
                print("GAMMA REAL ROOT COUNT",G.count_roots(-sp.oo,sp.oo))
                found=True
                break
        if found: break
    if found: break
```
