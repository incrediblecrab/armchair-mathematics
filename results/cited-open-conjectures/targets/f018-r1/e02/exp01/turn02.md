```python
from math import comb
from fractions import Fraction

def C(n, j):
    return comb(n, j) if 0 <= j <= n else 0

def check(k, m):
    # u=a*b, x=1+c, N=k+1. In a fixed f^(i-k) slice, let j count
    # selections of e*(1+c)/u from t^i. Write v,l for the selections
    # of (1+u)/(a*c) and e/(a*d) from p35^m, respectively.
    # Fixing a and d in (a,u,c,d,e) coordinates fixes H=v+l, V=v-j.
    # Fixing e then fixes the index r of the scalar W_i(e).
    N = k+1
    total = mass = sharp = newton_fail = negative = 0
    best = None
    for i in range(N+1):
        weights = [sum(C(k,i-z)*C(k-i+z,r) for z in (0,1))
                   for r in range(k+1)]
        nr = sum(w > 0 for w in weights)
        for H in range(m+1):
            for V in range(-i,H+1):
                js = [(j, C(i,j)*C(H,V+j)) for j in range(i+1) if 0 <= V+j <= H]
                # Apart from a positive scalar and c^(-N-V), the row is
                # [u^h] sum_j weight_j (x+u)^(N-j) x^j (1+u)^(V+j).
                for h in range(N+V+1):
                    by_x = [sum(w*C(N-j,b)*C(V+j,h-b) for j,w in js)
                            for b in range(N+1)]  # coefficient of x^(N-b)
                    row = [sum(by_x[b]*C(N-b,q) for b in range(N-q+1))
                           for q in range(N+1)]
                    mass += sum(row)*comb(m,H)*sum(weights)
                    for q in range(1,N):
                        L,M,R = row[q-1:q+2]
                        if L*R == 0:
                            continue
                        total += nr
                        negative += nr*(M*M < L*R)
                        # Newton's stronger bound for a polynomial of degree <= N.
                        diff = M*M*q*(N-q) - L*R*(q+1)*(N-q+1)
                        sharp += nr*(diff == 0)
                        newton_fail += nr*(diff < 0)
                        if best is None or M*M*best.denominator < L*R*best.numerator:
                            best = Fraction(M*M,L*R)
    # Independently evaluate all seed variables at 1: s=3,t=5,p27=8,p28=11.
    assert mass == 8*11**k*4**m
    return total, negative, newton_fail, sharp, best

counts = iter([5457,15925,34969,21896,62000,133848,118473,318725,667777])
for k in (1,2,4):
    for m in (16,24,32):
        res = check(k,m)
        assert res[0] == next(counts)
        print((k,m), "pairs, negative, Newton failures, Newton equalities, min ratio:", res, flush=True)
```
