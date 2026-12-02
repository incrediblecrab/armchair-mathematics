```python
from fractions import Fraction as F
from functools import cache
from math import prod

@cache
def gb(n,k,q):
    if k < 0 or k > n: return 0
    if k == 0 or k == n: return 1
    return gb(n-1,k-1,q) + q**k * gb(n-1,k,q)

def mul(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j] += x*y
    return c

# G_n is Gamma for the full lattice of subspaces of F_q^n.
@cache
def G(n,q):
    if n <= 2: return (1,)
    d = n-1
    a = [0]*(1+d//2)
    for k,x in enumerate(G(d,q)): a[k] += q**d*x
    for i in range(1,d):
        h = gb(d,i,q)*q**(d-i)
        for k,x in enumerate(mul(G(i,q),G(d-i,q))): a[k+1] += h*x
    return tuple(a)

# Rows multiply p_0,...,p_d. The last row vanishes after cancellation.
def rows(d,q):
    m = d//2+1
    a = [[0]*m for _ in range(d+1)]
    a[0][:len(G(d,q))] = G(d,q)
    for i in range(1,d):
        for k,v in enumerate(mul(G(i,q),G(d-i,q))):
            a[i][1+k] = gb(d,i,q)*v
    return a

# Independent construction: count flags by the first rank outside infinity;
# Boolean inversion gives beta, then apply Theorem 4.9.
def flagrows(d,q):
    def ways(dims):
        return prod(gb(d-u,v-u,q) for u,v in zip([0]+dims,dims))
    full = (1<<d)-1
    beta = []
    for mask in range(full+1):
        t = [j+1 for j in range(d) if mask>>j&1]
        a = [0]*(d+1)
        a[d] = ways(t)
        for j,r in enumerate(t):
            a[r-1] += ways(t[:j]+[v-1 for v in t[j:]])
        beta.append(a)
    for j in range(d):
        for s in range(full+1):
            if s>>j&1:
                beta[s] = [v-w for v,w in zip(beta[s],beta[s^(1<<j)])]
    a = [[0]*(d//2+1) for _ in range(d+1)]
    for s in range(1<<(d-1)):
        if s & (s<<1): continue
        for i,v in enumerate(beta[full^s]): a[i][s.bit_count()] += v
    return a

def evalrows(a,t):
    # Evaluate at -t, clearing the same positive denominator from each row.
    k = len(a[0])-1
    powers = [(-t.numerator)**j*t.denominator**(k-j) for j in range(k+1)]
    return [sum(x*y for x,y in zip(row,powers)) for row in a]

def bounds(v,q):
    # Optimize over every endpoint ratio 1/q or 1. Common scale is q^d.
    lo = hi = v[-1]
    scale = 1
    for u in v[-2::-1]:
        scale *= q
        lo = scale*u + min(lo,q*lo)
        hi = scale*u + max(hi,q*hi)
    return lo,hi

def cuts(a,d,q):
    k = d//2
    assert bounds([v[0] for v in a],q)[0]>0
    assert bounds([v[-1] for v in a],q)[0]>0
    grid = sorted({F(b,16)*F(2)**e for e in range(-10,q.bit_length()+2*d+4)
                                     for b in range(16,32)})
    out = []
    for t in grid:
        lo,hi = bounds(evalrows(a,t),q)
        if (hi<0 if len(out)%2==0 else lo>0):
            out.append(t)
            if len(out)==k-1: break
    return out

for d in (6,7,8):
    for q in (2,3,4,5,8,9,16,25,64,256,1024):
        a = rows(d,q)
        assert flagrows(d,q)==a, (d,q)
        cut = cuts(a,d,q)
        print(d,q,"PASS" if len(cut)==d//2-1 else "GRID MISS",*[str(t) for t in cut])
        if q==2 and d==6: print("rows, ascending:",a)
```
