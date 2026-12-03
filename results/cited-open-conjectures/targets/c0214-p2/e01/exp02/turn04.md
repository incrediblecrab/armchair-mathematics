```python
from fractions import Fraction
from itertools import product
from math import factorial
from operator import sub
from time import monotonic
import sys

sys.set_int_max_str_digits(0)
start = monotonic()

def degree(h, n):
    return (2*n+1)*h+2

def direct(h, n, t):
    lam = [1+j*h for j in range(n+1, -1, -1)]
    mu = [1+j*h for j in range(n-1, -1, -1)] + [0, 0]
    diagonals = [[] for _ in range(lam[0])]
    for i, (l, m) in enumerate(zip(lam, mu)):
        for d in range(m, l):
            diagonals[d].append((i, i+d))
    assert sum(map(len, diagonals)) == degree(h, n)
    prev, dp = [], {(): 1}
    for cells in diagonals:
        assert 1 <= len(cells) <= 2
        edges = [(a, b, 1) for a, (i,j) in enumerate(prev)
                 for b, c in enumerate(cells) if c == (i,j+1)]
        edges += [(a, b, -1) for a, (i,j) in enumerate(prev)
                  for b, c in enumerate(cells) if c == (i-1,j)]
        nxt = {}
        for v in product(range(t), repeat=len(cells)):
            nxt[v] = sum(count for u, count in dp.items()
                         if all(s*(v[b]-u[a]) >= 0 for a,b,s in edges))
        prev, dp = cells, nxt
    return sum(dp.values())

def evaluations(h, ns):
    m = max(ns)
    end = degree(h, m)+1
    # In x=t-p coordinates put D_j(x)=binom(x+j(h-1),jh).
    # T D_j = D_{j+1}(t+1) - D_{j+1}(x), T=H^T H^(h-1).
    # For columns T^n 1, T^(n+1) 1 the determinant has the required sign.
    J = m+2
    D = [1]+[0]*(J-1)
    S = [0]*J
    M = [[0]*k for k in range(J)]
    out = {n: [] for n in ns}
    for t in range(end+1):
        for k in range(1, J):
            row, sk, dk = M[k], S[k], D[k]
            if t >= k:
                for j in range(k):
                    row[j] += D[j]*sk-dk*S[j]
        S = [a+b for a,b in zip(S,D)]
        x = t+1
        D = [1]+[0 if x<j else 1 if x==j else D[j]*(x+j*(h-1))//(x-j)
                  for j in range(1,J)]
        weights = [D[j] if j%2 else -D[j] for j in range(1,J)]
        a = [1]
        for r in range(1,J):
            a.append(sum(v*w for v,w in zip(reversed(a),weights)))
        for n in ns:
            if t > degree(h,n)+1:
                continue
            u = [(-1)**j*a[n-j] for j in range(n+1)] + [0]
            v = [(-1)**j*a[n+1-j] for j in range(n+2)]
            out[n].append(sum(
                v[k]*sum(b*c for b,c in zip(u,M[k]))
                - u[k]*sum(b*c for b,c in zip(v,M[k]))
                for k in range(1,n+2)))
    return out

def coefficients(values):
    N = len(values)-2
    d = []
    while len(values)>1:
        d.append(values[0])
        values = list(map(sub, values[1:], values))
    assert values == [0] and d[-1] > 0
    c, den = [d[-1]], 1
    for k in range(N-1,-1,-1):
        den *= k+1
        c = [d[k]*den-k*c[0]] + [x-k*y for x,y in zip(c,c[1:])] + [c[-1]]
    assert c[0] == 0 and sum(c) == den == factorial(N)
    return c, den

groups = [
    (1000,[1]), (512,[1,2]), (256,[1,2,3]),
    (128,[2,3,4,6,8]), (64,[3,4,8,12,16]),
    (32,[8,12,16,24,32]), (16,[16,24,32,40]),
    (8,[32,48,64]), (4,[64,96,128]), (3,[80,112,144]),
]

shapes = terms = zeros = negatives = 0
for h,ns in groups:
    vals = evaluations(h,ns)
    for n in ns:
        N = degree(h,n)
        assert N>400 and len(vals[n])==N+2
        assert vals[n][1]==1 and all(vals[n][t]==direct(h,n,t) for t in (2,3))
        c,den = coefficients(vals[n])
        shapes += 1
        terms += N
        zeros += c[1:].count(0)
        bad = [j for j,x in enumerate(c) if x<0]
        negatives += len(bad)
        if bad:
            j = bad[0]
            print("NEGATIVE h,n,N,degree,coefficient:",
                  h,n,N,j,Fraction(c[j],den),flush=True)
        if n==1:
            print("h, floor(10^8 h^3 [t]P):",h,(10**8*h**3*c[1])//den,flush=True)
    print("h, tested n, max degree, accumulated shapes/terms/zeros/negatives, seconds:",
          h,ns,degree(h,max(ns)),shapes,terms,zeros,negatives,
          round(monotonic()-start,1),flush=True)
    if monotonic()-start>210:
        break
```
