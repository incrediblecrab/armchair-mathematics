```python
from math import comb
from functools import cache

# Independent flag-count computation, using the upper-extension weights
# and Theorem 4.9 rather than incidence-matrix inversion.
@cache
def gamma(m,n,q):
    states = sorted((i+j+b,i,j,b)
                    for i in range(min(m,5)+1) for j in range(min(n,5-i)+1)
                    for b in (0,1) if i+j+b <= 5 and (not b or i+j))
    ends = {}
    f = [0]*32
    for R,k,l,B in states:
        if not R:
            row = {0:1}
        else:
            row = {}
            bit = 1 << (R-1)
            for (r,i,j,b),prev in ends.items():
                if r >= R or i > k or j > l or b > B:
                    continue
                w = comb(m-i,k-i)*comb(n-j,l-j)
                if B == 0:
                    w *= 2**(k-i)*q**(l-j)
                for mask,v in prev.items():
                    s = mask | bit
                    row[s] = row.get(s,0)+w*v
        ends[R,k,l,B] = row
        for mask,v in row.items():
            f[mask] += v
    h = f[:]
    for i in range(5):
        for s in range(32):
            if s & (1<<i):
                h[s] -= h[s^(1<<i)]
    g = [0]*3
    for s in range(16):
        if not (s & (s<<1)):
            g[s.bit_count()] += h[31^s]
    return tuple(g)

# A smaller sign certificate: if 4*b-16*a-c>0, the gamma quadratic
# takes a negative value at -1/4. Each flag uses at most five legs.
# Expand every q choices as 2+(q-2). Each newly occupied leg gets a
# point choice at most once. With N=m+n, the coefficient for a fixed
# subset of j marked rich legs is independent of which legs they are
# and has degree <=5-j in N (at most 5-j other legs participate).
# Thus g = sum C(n,j)(q-2)^j C(N-6,k) T[j,k], j+k<=5.
def diff(values):
    return [b-a for a,b in zip(values,values[1:])]

def leading_diffs(values):
    out = []
    while values:
        out.append(values[0])
        values = diff(values)
    return out

def table(stat):
    by_N = [leading_diffs([stat(*gamma(N-n,n,3)) for n in range(6)])
            for N in range(6,12)]
    T = [leading_diffs([v[j] for v in by_N]) for j in range(6)]
    assert all(v == 0 for j,row in enumerate(T) for v in row[6-j:])
    return [row[:6-j] for j,row in enumerate(T)]

stats = (lambda a,b,c:a, lambda a,b,c:c, lambda a,b,c:4*b-16*a-c)
tables = [table(stat) for stat in stats]
for label,T in zip(("gamma0","gamma2","-16 gamma(-1/4)"),tables):
    print(label, "Newton rows indexed by j; within rows k starts at 0")
    for row in T:
        print(row)
    print("minimum coefficient:", min(min(row) for row in T))

for m,n,q in [(1,5,3),(5,1,3),(8,9,17),(1,32,211),(40,1,1009)]:
    g = gamma(m,n,q)
    for T,stat in zip(tables,stats):
        assert stat(*g) == sum(comb(n,j)*(q-2)**j*comb(m+n-6,k)*v
                               for j,row in enumerate(T) for k,v in enumerate(row))
    print((m,n,q),"gamma",g,"D",g[1]**2-4*g[0]*g[2])
```
