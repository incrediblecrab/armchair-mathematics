```python
from itertools import accumulate
from math import comb, factorial
from fractions import Fraction

R = 72

def gammas(m):
    B, V = [1], [[1]]
    for r in range(1, R + 1):
        a = 1 + (r-1)*m
        B = [a*v+w for v,w in zip(B+[0], [0]+B)]
        D = [0]*(r+1)
        for j in range(r-1):
            for k,v in enumerate(V[j]):
                w = B[j]*v
                D[k+1] += w
                D[k+r-j] -= w
        V.append(list(accumulate(D))[:r])
        H = V[r].copy()
        for j in range(r):
            for k,v in enumerate(V[j]):
                H[k] += B[j]*v
        assert H == H[::-1] and H[0] == B[0]
        g = []
        for k in range((r-1)//2+1):
            g.append(H[k] - sum(comb(r-1-2*i,k-i)*v for i,v in enumerate(g)))
        yield r,g

# Interpolate gamma in u=m-3 in the ordinary power basis, so a
# coefficient-sign certificate will cover the entire real ray u>=0.
samples = [[] for _ in range(R+1)]
for h in range(R+1):
    for r,g in gammas(3+h):
        if h <= r:
            samples[r].append(g)
graphs = dict(gammas(1))

def power_rows(values):
    n = len(values)-2
    width = len(values[0])
    rows = [[0]*width for _ in range(n+1)]
    fall = [1]
    for h in range(n+1):
        fac = factorial(h)
        c = [v//fac for v in values[0]]
        assert all(v*fac == w for v,w in zip(c,values[0]))
        for j,a in enumerate(fall):
            if a:
                row = rows[j]
                for k,v in enumerate(c):
                    row[k] += a*v
        fall = [b-h*a for a,b in zip(fall+[0],[0]+fall)]
        values = [[b-a for a,b in zip(v,w)] for v,w in zip(values,values[1:])]
    assert len(values)==1 and not any(values[0])
    return rows

def at(p, a, q):
    # Return 2^(q*d) p(-a/2^q).
    v, shift = p[-1], 0
    for c in reversed(p[:-1]):
        shift += q
        v = (c << shift) - a*v
    return v

def separators(rows, r, bits=4):
    # A common alternating sign sequence certifies d distinct negative
    # roots simultaneously for every nonnegative combination with
    # positive weight on row zero.
    d = len(rows[0])-1
    assert all(p[0]>0 for p in rows)
    cuts, want = [(0,0)], -1
    b = 1 << bits
    for e in range(-2*r, r+1):
        for h in range(b):
            a, q = b+h, bits-e
            if q < 0:
                a, q = a << (-q), 0
            if want*at(rows[0],a,q)<=0:
                continue
            if all(want*at(p,a,q)>0 for p in reversed(rows[1:])):
                cuts.append((a,q))
                want = -want
                if len(cuts)==d+1:
                    return cuts
    return cuts

def audit(rows, r):
    cuts = separators(rows,r)
    if len(cuts) < len(rows[0]):
        cuts = separators(rows,r,6)
    return cuts

miss_graph, miss_order = [], []
for r in range(3,R+1):
    if r >= 8:
        cuts1 = audit([graphs[r]],r)
        if len(cuts1) != len(graphs[r]):
            miss_graph.append((r,len(cuts1)-1))
    rows = power_rows(samples[r])
    assert rows[0] == samples[r][0]
    assert [sum(p[k]*(-2)**i for i,p in enumerate(rows))
            for k in range(len(rows[0]))] == graphs[r]
    cuts = audit(rows,r)
    if len(cuts) != len(rows[0]):
        miss_order.append((r,len(cuts)-1))
    if r == 8:
        print("rank 8: common cuts s=-t", [str(Fraction(a,1<<q)) for a,q in cuts])
        print("minimum signed power coefficient of 2^(qd) G(3+u,-a/2^q) at each cut:",
              [min((-1)**i * at(p,a,q) for p in rows) for i,(a,q) in enumerate(cuts)])
    if r % 12 == 0:
        print("through rank",r,"unresolved: m=1",miss_graph,"m>=3",miss_order,flush=True)
print("final unresolved (rank, alternating intervals found):",miss_graph,miss_order)
```
