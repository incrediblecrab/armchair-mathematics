```python
from functools import cache
from math import comb, lcm
from fractions import Fraction
from collections import Counter

@cache
def C(n, r):
    if r < 0:
        return 0
    if n < 0:
        return (-1)**r * comb(r - n - 1, r)
    return comb(n, r) if r <= n else 0

def det(a):
    a = [row[:] for row in a]
    n = len(a)
    sign = prev = 1
    for j in range(n - 1):
        p = next((p for p in range(j, n) if a[p][j]), None)
        if p is None:
            return 0
        if p != j:
            a[p], a[j] = a[j], a[p]
            sign = -sign
        pivot = a[j][j]
        for i in range(j + 1, n):
            b = a[i][j]
            for h in range(j + 1, n):
                a[i][h] = (pivot * a[i][h] - b * a[j][h]) // prev
        prev = pivot
    return sign * a[-1][-1]

def shapes(k, mask):
    mu = tuple(2*i - 1 + ((mask >> (i-1)) & 1) for i in range(k, 0, -1))
    lam = tuple(i for i in range(2*k+2, 0, -1) if i not in mu)
    return lam, mu

def ordinary(lam, inner, t):
    # Row ends and inner ends in ordinary coordinates are lam[i]+i
    # and inner[i]+i (zero-based i).
    return det([[C(t-1+x-y+i-j, x-y) for j,y in enumerate(inner)]
                for i,x in enumerate(lam)])

def threshold(lam, mu, z, t):
    # This one determinant sums ALL intermediate determinant products
    # F_nu(z) G_nu(t-z). For positive z<t, fix the two diagonal labels
    # h (zero-based) in [0,z) and [z,t). Delete the first east step of
    # each of the last two LGV paths. Their remaining sources have x=0,
    # heights j+h (using the same height origin for every path).
    # These two ranges are separated, so the sources stay ordered.
    # Multilinearity sums the two source columns independently;
    # the hockey-stick identity gives the differences below.
    k = len(mu)
    a = []
    for i,x in enumerate(lam):
        row = [C(t-1+x-y+i-j, x-y) for j,y in enumerate(mu)]
        def prefix(h, j):
            return C(t-1+x+i-j-h, x)
        row.extend((prefix(0,k)-prefix(z,k),
                    prefix(z,k+1)-prefix(t,k+1)))
        a.append(row)
    return det(a)

def differences(values):
    while values:
        yield values[0]
        values = [b-a for a,b in zip(values, values[1:])]

def bernoulli(values):
    # B(binomial(z,s)) = (-1)^s/(s+1), including B_1 = -1/2.
    den = lcm(*range(1, len(values)+1))
    return Fraction(sum((-1)**s * v * (den//(s+1))
                        for s,v in enumerate(differences(values))), den)

def linear(values):
    return sum((Fraction((-1)**(s-1)*v, s)
                for s,v in enumerate(differences(values)) if s), Fraction())

def midcount(lam, mu):
    counts = {lam[0]+1: 1}
    for lo,hi in zip(mu+(1,), lam):
        counts = {v:sum(n for u,n in counts.items() if u>v)
                  for v in range(lo,hi+1)}
    return sum(counts.values())

# N=14,16 are the complementary-cut widths already in the research log.
# Scan the two new widths first, without rerunning those earlier cuts.
for k in (8, 9):
    records = []
    target = Fraction(1, (2*k+3)*comb(2*k+2,k+1))
    for mask in range(1 << k):
        lam,mu = shapes(k,mask)
        m = sum(lam)-sum(mu)
        # For Q the final padded inner part is -1 instead of 0.
        # At t=0 its determinant matrix is strictly lower triangular
        # with unit subdiagonal. Only the top-right derivative survives.
        if mask in (0, (1<<k)-1):
            qvals = [ordinary(lam, mu+(0,-1), t) for t in range(m+2)]
            assert linear(qvals) == target
        count = midcount(lam,mu)
        assert threshold(lam,mu,1,2) == count  # every F(1)G(1)=1
        vals = [threshold(lam,mu,z,0) for z in range(m+2)]
        assert list(differences(vals))[-1] == 0
        subtotal = bernoulli(vals[:-1])
        records.append((subtotal,mask,m,count))
    print("k",k,"tested",len(records),"target",target,
          "subtotal signs",dict(Counter((s>0)-(s<0) for s,*_ in records)),
          "overshoots",sum(s>target for s,*_ in records),
          "equalities",sum(s==target for s,*_ in records),
          "total intermediate terms",sum(r[3] for r in records),flush=True)
    for name,value in (("maximum",max(r[0] for r in records)),
                       ("minimum",min(r[0] for r in records))):
        tied = [r for r in records if r[0]==value]
        s,mask,m,count = tied[0]
        print(name,"subtotal",s,"gap",target-s,"subtotal/target",s/target,
              "ties",len(tied),"first mask",mask,"cells",m,"terms",count,
              "lambda,mu",shapes(k,mask),flush=True)
    for s,mask,m,count in records:
        if s>target:
            print("CANDIDATE",k,mask,shapes(k,mask),"linear",target-s,flush=True)
```
