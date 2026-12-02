```python
from functools import cache
from math import comb, factorial

def differences(values):
    row = list(values)
    out = []
    while row:
        out.append(row[0])
        row = [b-a for a,b in zip(row, row[1:])]
    return out

def gamma_samples(g, r, n0, q):
    @cache
    def gauss(a, i):
        if i == 0 or i == a:
            return 1
        return gauss(a-1, i-1) + q**i * gauss(a-1, i)

    @cache
    def reduced(A, B, d):
        # Proper ranks of this interval are those of PG(A-1,q) plus B coloops.
        # chi^rev has coefficient sum(mu) at each such rank. Its top
        # coefficient makes chi^rev(1)=0, so division needs only prefix sums.
        out, prefix = [], 0
        for k in range(d):
            prefix += (-1)**k * sum(gauss(A,a)*comb(B,k-a)*q**(a*(a-1)//2)
                                    for a in range(max(0,k-B), min(A,k)+1))
            out.append((-1)**(d+1)*prefix)
        return out

    H = {(0,0): [1]}
    def solve(A, B, k):
        p = [0]*k
        for (i,j), h in H.items():
            d = k-i-j
            if i>A or j>B or d<=0:
                continue
            mult = gauss(A,i)*comb(B,j)
            ker = reduced(A-i,B-j,d)
            for e,c in enumerate(h):
                for f,b in enumerate(ker):
                    p[e+f] += mult*c*b
        assert p == p[::-1]
        return p

    for k in range(1,r):
        for i in range(min(g,k)+1):
            H[i,k-i] = solve(i,k-i,k)
    samples = []
    for n in range(n0,n0+r):
        h = solve(g,n,r)
        gamma = []
        for k in range((r-1)//2+1):
            gamma.append(h[k]-sum(c*comb(r-1-2*j,k-j)
                                  for j,c in enumerate(gamma)))
        samples.append(gamma)
    return samples

def disc(G):
    a,b,c = G[:3]
    if len(G)==3:
        return b*b-4*a*c
    d = G[3]
    return b*b*c*c-4*a*c**3-4*d*b**3-27*d*d*a*a+18*a*b*c*d

def to_power(newton):
    # Return degree! times the polynomial, in ascending monomial order.
    m = len(newton)-1
    out = [0]*(m+1)
    fall = [1]
    for k,c in enumerate(newton):
        w = c*(factorial(m)//factorial(k))
        for j,t in enumerate(fall):
            out[j] += w*t
        fall = [a-k*b for a,b in zip([0]+fall,fall+[0])]
    return out

def shift(p, a):
    return [sum(c*comb(k,j)*a**(k-j) for k,c in enumerate(p) if k>=j)
            for j in range(len(p))]

def segment(p, L):
    # (1+t)^m p(L*t/(1+t)), t>=0
    m = len(p)-1
    return [sum(p[j]*L**j*comb(m-j,h-j) for j in range(h+1))
            for h in range(m+1)]

def sign_certificate(rows):
    if all(c>=0 for p in rows for c in p) and rows[0][0]>0:
        return "all ordinary n-shift coefficients nonnegative", sum(c>0 for p in rows for c in p)
    for L in (1,2,4,8,16,24,32):
        head = [segment(p,L) for p in rows]
        tail = [shift(p,L) for p in rows]
        if all(c>=0 for group in (head,tail) for p in group for c in p) and min(head[0][0],tail[0][0])>0:
            return "positive on [0,L] and [L,infinity) by two power-basis charts", L
    L = 24
    tail = [shift(p,L) for p in rows]
    if any(c<0 for p in tail for c in p):
        return "inconclusive on tail"
    for j in range(L):
        head = [segment(shift(p,j),1) for p in rows]
        if any(c<0 for p in head for c in p) or head[0][0]<=0:
            return "inconclusive on unit interval", j
    return "positive on each unit interval up to L and the tail", L

for g,r,n0,du,dv in [(6,6,0,10,28),(4,7,4,24,24)]:
    columns = []
    for v in range(dv+2):
        samples = gamma_samples(g,r,n0,v+2)
        polys = [differences(coords) for coords in zip(*samples)]
        D = []
        for u in range(du+2):
            D.append(disc([sum(c*comb(u,j) for j,c in enumerate(p) if j<=u)
                           for p in polys]))
        nw = differences(D)
        assert nw[-1]==0
        columns.append(nw[:-1])
    table = [differences(col) for col in zip(*columns)]
    assert all(row[-1]==0 for row in table)
    table = [row[:-1] for row in table]
    cols = list(zip(*table))
    print("family",g,r,"unscaled disc at origin",table[0][0],
          "positive/zero/negative Newton entries",
          [sum((int(c>0)-int(c<0))==k for row in table for c in row) for k in (1,0,-1)])
    print("real n, integer q certificate:", sign_certificate([to_power(col) for col in cols]))
    power_rows = [to_power(row) for row in table]
    print("real n AND real q certificate:",
          sign_certificate([to_power(col) for col in zip(*power_rows)]),flush=True)
```
