```python
from functools import cache
from fractions import Fraction
from math import comb, factorial
from collections import Counter

@cache
def C(n, r):
    if r < 0:
        return 0
    assert n >= 0
    return comb(n, r) if n >= r else 0

@cache
def pinned_pair(k, i, x, j, y, t):
    # Pin the penultimate diagonal label to a=t-1-h and sum the last
    # label over b>=a. The two LGV columns at row i are binom(A,x-1)
    # and binom(A,x), the latter by hockey-stick summation.
    if t == 0:
        return 0
    h = t-1
    A, B = h+x+i-k-1, h+y+j-k-1
    return (pinned_pair(k,i,x,j,y,t-1)
            + C(A,x-1)*C(B,y) - C(A,x)*C(B,y-1))

def fillings(k, lam, mu, t):
    n = k+2
    # Eliminate the k fixed source columns once for every diagonal-label
    # pair. The identity block tracks the last two determinant columns.
    A = [[C(t-1+x-y+i-j, x-y) for j,y in enumerate(mu)]
         + [int(i == j) for j in range(n)] for i,x in enumerate(lam)]
    prev = 1
    for j in range(k):
        pivot = A[j][j]
        assert pivot > 0
        top = A[j][j+1:]
        for i in range(j+1,n):
            v = A[i][j]
            A[i][j+1:] = [(pivot*w-v*b)//prev for w,b in zip(A[i][j+1:],top)]
        prev = pivot
    L, R = A[k][k:], A[k+1][k:]
    total = sum((L[i]*R[j]-L[j]*R[i])*pinned_pair(k,i,x,j,lam[j],t)
                for i,x in enumerate(lam) for j in range(i+1,n))
    value, remainder = divmod(total,prev)
    assert remainder == 0
    return value

@cache
def scaled_basis(m):
    # Row j consists of the coefficients of m! binom(t,j).
    falling = [1]
    result = []
    for j in range(m+1):
        scale = factorial(m)//factorial(j)
        result.append([scale*v for v in falling])
        falling = [a-j*b for a,b in zip([0]+falling,falling+[0])]
    return result

for k, expected_min, expected_ideals in (
    (8,Fraction(2201489,1061790830100),(76096,63040)),
    (9,Fraction(23631521,47704745152350),(259808,215232))):
    target = Fraction(1,(2*k+3)*comb(2*k+2,k+1))
    signs = Counter()
    linears = []
    witnesses = []
    for mask in range(1<<k):
        mu = tuple(2*i-1+((mask>>(i-1))&1) for i in range(k,0,-1))
        lam = tuple(v for v in range(2*k+2,0,-1) if v not in mu)
        m = sum(lam)-sum(mu)
        vals = [0]+[fillings(k,lam,mu,t) for t in range(1,m+2)]
        assert vals[1] == 1
        if mask < 2:
            assert vals[2] == expected_ideals[mask]
        c = []
        while vals:
            c.append(vals[0])
            vals = [b-a for a,b in zip(vals,vals[1:])]
        assert c.pop() == 0 and c[m] > 0
        coeff = [0]*(m+1)
        for cj,row in zip(c,scaled_basis(m)):
            for s,v in enumerate(row):
                coeff[s] += cj*v
        assert coeff[0] == 0 and sum(coeff) == factorial(m)
        ell = Fraction(coeff[1],factorial(m))
        linears.append(ell)
        signs.update((v>0)-(v<0) for v in coeff[1:])
        if min(coeff) < 0:
            s = next(s for s,v in enumerate(coeff) if v<0)
            witnesses.append((mask,lam,mu,s,Fraction(coeff[s],factorial(m)),c))
    print("k",k,"shapes",len(linears),"positive-degree coefficient signs",dict(signs),
          "min linear",min(linears),"minimizing masks",
          [i for i,v in enumerate(linears) if v==min(linears)],
          "max linear",max(linears),"max attained exactly on odd masks",
          all((v==max(linears))==bool(i&1) for i,v in enumerate(linears)),
          "witnesses",witnesses,flush=True)
    assert min(linears) == expected_min and max(linears) == 2*target
```
