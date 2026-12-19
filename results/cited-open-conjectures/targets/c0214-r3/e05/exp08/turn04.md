```python
from fractions import Fraction as Q
from math import comb, factorial
from functools import cache
from itertools import product
import sympy as sp

@cache
def beta(i,j):
    return Q(factorial(i-1)*factorial(j-1), factorial(i+j-1))

def main_term(h,r,x):
    return sum((beta(x+1,h+l) for l in range(1,r)), Q(0)) + 2*beta(x+1,h+r)

# In the cofactor for rows 1,j, the paths not forced horizontal have
# one north step each. Their columns, shifted back by their source row,
# form a weakly decreasing list, each in [h,M-s-1], last in [h,h+r-1].
def correction_bound(h,r,x):
    M = h+x
    total = Q(0)
    for j in range(2,h+1):
        candidates = []
        for s in range(min(j-2,x-r)+1):
            L = h-j
            paths = sum(comb(x-s-m+L-1,L) for m in range(r))
            a,b = M-j,M-s-1
            candidates.append(paths*(b-a)*Q(factorial(a)*factorial(b),
                                             factorial(a+b+2)))
        total += max(candidates)
    return total

def minor_check(S,E,r):
    h = len(S)
    ends = E+[h+r]
    for j in range(2,h+2):
        ks = list(range(j-1,h))
        ways = {E[0]: 1}
        for k in ks:
            ways = {p:sum(v for q,v in ways.items() if q>=p)
                    for p in range(S[k-1],ends[k+1]-1+1)}
        actual = sum(ways.values())
        def entry(i,k):
            n = ends[i-1]-S[k-1]
            m = n+1+k-i
            return comb(n,m) if 0 <= m <= n else 0
        T = sp.Matrix([[entry(i,k) for k in range(1,h)]
                       for i in range(2,h+2) if i!=j]).det()
        assert actual == T, (S,E,r,j,actual,T)

for h in (5,6,7):
    for w in (4,5):
        for gaps in product((1,w-2),repeat=h-1):
            S = [h]
            for g in reversed(gaps):
                S.append(S[-1]+g)
            S.reverse()
            minor_check(S,[v+w-1 for v in S],1)
for w in range(3,14):
    minor_check([9,7,5,5,5],[w+8,w+7,w+6,w+5,w+4],2)
print("One-north-step path multiplicities agree with all selected cofactors.",flush=True)

X = 16
Y = sp.Symbol("Y")
for h in range(1,8):
    for r in (1,2):
        # Certify the tail termwise after division by B(x+1,h+1).
        for j in range(2,h+1):
            for s in range(j-1):
                for m in range(r):
                    x = X+Y
                    M = h+x
                    D = (x-s-m)*(2*M-s-j+2)*(2*M-s-j+3)*(x+1)
                    N = (x-s-m+h-j)*(M+1-j)*(M-s)*(M+2)
                    assert all(c>0 for c in sp.Poly(D-N,Y).all_coeffs()),(h,r,j,s,m)
        peak,arg = max((correction_bound(h,r,x)/main_term(h,r,x),x)
                       for x in range(r,X+1))
        tail = correction_bound(h,r,X)/beta(X+1,h+1)
        global_bound = max(peak,tail)
        print("h,r",h,r,"peak through x=16",peak,"at",arg,
              "tail bound",tail,"global correction/main <=",global_bound,
              "strictly positive",global_bound<1,flush=True)
```
