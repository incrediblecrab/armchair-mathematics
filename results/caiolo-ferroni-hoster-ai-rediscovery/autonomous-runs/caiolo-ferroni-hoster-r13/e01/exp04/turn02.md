```python
from itertools import product
from functools import cache
from math import comb
from collections import defaultdict
import sympy as sp
from sympy.polys.rings import ring

R, q, s = ring("q,s", sp.ZZ)
zero, one = R.zero, R.one

@cache
def G(n, k, t):
    if k == 0 or k == n:
        return one
    return G(n-1, k-1, t) + (q,s)[t]**k * G(n-1, k, t)

def from_definitions(delete):
    states = sorted((T for T in product(range(4), range(4), range(2))
                     if not (delete and T == (0,0,1))), key=sum)
    ranks = list(map(sum, states))
    Z, M, H = {}, {}, []
    for b,(i,j,c) in enumerate(states):
        for a,(u,v,e) in enumerate(states[:b+1]):
            if u <= i and v <= j and e <= c:
                Z[a,b] = (G(i,u,0)*G(j,v,1) *
                          q**((c-e)*u)*s**((c-e)*v))
        M[b,b] = one
        for a in range(b):
            if (a,b) in Z:
                M[a,b] = -sum((M[a,k]*Z[k,b] for k in range(a,b)
                               if (a,k) in M and (k,b) in Z), zero)
        if b == 0:
            H.append([one])
            continue
        row = [zero]*ranks[b]
        for a in range(b):
            if (a,b) not in Z:
                continue
            d = ranks[b]-ranks[a]
            # K = (chi^rev)^sgn: sum the reversed monomials of mu * zeta^rev.
            K = [zero]*(d+1)
            for k in range(a,b+1):
                if (a,k) in M and (k,b) in Z:
                    h = ranks[k]-ranks[a]
                    K[h] = K[h] + (-1)**d*M[a,k]*Z[k,b]
            assert sum(K, zero) == zero
            # Coefficients of K/(x-1), then H * bar(K) = -I.
            coeff = zero
            for h in range(d):
                coeff = coeff-K[h]
                for l,hl in enumerate(H[a]):
                    row[l+h] = row[l+h] + hl*coeff
        H.append(row)
    p = H[-1]
    assert p == p[::-1]
    gamma = []
    for k in range(4):
        gamma.append(p[k]-sum((gamma[j]*comb(6-2*j,k-j)
                               for j in range(k)), zero))
    return gamma

def shift(P):
    C = defaultdict(int)
    for (i,j),a in P.items():
        for u in range(i+1):
            t = int(a)*comb(i,u)*2**(i-u)
            for v in range(j+1):
                C[u,v] += t*comb(j,v)*2**(j-v)
    return C

for delete in (False,True):
    a,b,c,d = from_definitions(delete)
    D = b*b*c*c - 4*a*c**3 - 4*b**3*d - 27*a*a*d*d + 18*a*b*c*d
    print("deletion" if delete else "parallel connection")
    print("gamma_0 =", a)
    for i,P in enumerate((a,b,c,d)):
        C = shift(P)
        print("gamma", i, "value at (2,2)", C[0,0],
              "negative shifted coefficients", sum(t < 0 for t in C.values()))
        assert C[0,0] > 0 and min(C.values()) >= 0
    C = shift(D)
    assert set(C) == set(product(range(25),repeat=2))
    m = min(C.values())
    print("discriminant: constant", C[0,0], "minimum coefficient", m,
          "at", [ij for ij in C if C[ij] == m], "positive count", sum(t>0 for t in C.values()))
    assert m > 0
```
