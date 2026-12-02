```python
from math import factorial, gcd, prod
from functools import reduce
from itertools import product
from time import monotonic
from importlib.util import find_spec

print("accelerators:", {p: bool(find_spec(p)) for p in ("gmpy2", "flint")}, flush=True)

def moment_jets(x, N, V):
    jets = [[1] + [0]*V]
    for n in range(1, N+1):
        p = [x] + [0]*V
        for h in range(1, n):
            c, e = x+h, n-h
            for k in range(min(V,h), 0, -1):
                p[k] = c*p[k] + e*p[k-1]
            p[0] *= c
        jets.append(p)
    return jets

def det_jet(jets, J, V):
    r = len(J)
    A = [[jets[i+j] for j in J] for i in range(r)]
    scale = 1
    for j in range(r):
        g = reduce(gcd, (c for row in A for c in row[j]))
        scale *= g
        if g != 1:
            for row in A:
                row[j] = [c//g for c in row[j]]
    prev = [1] + [0]*V
    for k in range(r-1):
        top = A[k]
        piv = top[k]
        for i in range(k+1,r):
            row = A[i]
            a = row[k]
            for j in range(k+1,r):
                y, z = row[j], top[j]
                q = []
                for h in range(V+1):
                    c = sum(piv[l]*y[h-l] - a[l]*z[h-l] for l in range(h+1))
                    c -= sum(prev[h-l]*q[l] for l in range(h))
                    v, rem = divmod(c, prev[0])
                    assert rem == 0
                    q.append(v)
                row[j] = q
        prev = piv
    return [scale*c for c in A[-1][-1]]

def interpolated(values):
    # values at 1,...,L+1, followed by a held-out value at L+2
    data = values[:-1]
    newton = []
    for k in range(len(data)):
        c, rem = divmod(data[0], factorial(k))
        assert rem == 0
        newton.append(c)
        data = [y-x for x,y in zip(data,data[1:])]
    p = [newton[-1]]
    for k in range(len(newton)-2,-1,-1):
        a = k+1
        p = [newton[k]-a*p[0]] + [x-a*y for x,y in zip(p,p[1:])] + [p[-1]]
    z = 0
    for c in reversed(p):
        z = z*len(values)+c
    assert z == values[-1]
    return p

def run(r,s,g):
    start = monotonic()
    J = [s+k+g*(k >= r//2) for k in range(r)]
    D = sum(J) + r*(r-1)//2
    V = min(8,r//2)
    L = {v:sum(J[-v:]) for v in range(3,V+1)}
    samples = {v:[] for v in L}
    vand = prod(b-a for k,b in enumerate(J) for a in J[:k])
    for x in range(1,L[V]+3):
        jets = moment_jets(x,J[-1]+r-1,V)
        h = det_jet(jets,J,V)
        assert h[0] == vand*prod(jets[j][0] for j in J)
        for v in L:
            if x <= L[v]+2:
                q, rem = divmod(h[v],prod(jets[j][0] for j in J[:-v]))
                assert rem == 0
                samples[v].append(q)
    for v in L:
        q = interpolated(samples[v])
        p = q[:]
        for j in J[:-v]:
            for h in range(j):
                p = [h*p[0]] + [a+h*b for a,b in zip(p,p[1:])] + [p[-1]]
        assert len(p) == sum(J)+1
        bad = next(((t,c) for t,c in enumerate(p) if c<0),None)
        supp = [t for t,c in enumerate(p) if c]
        print((r,s,g,v), "positive/zero/negative",
              (sum(c>0 for c in p),p.count(0),sum(c<0 for c in p)),
              "support", (min(supp),max(supp)), "quotient negatives",sum(c<0 for c in q))
        if bad:
            t,c = bad
            print("COUNTEREXAMPLE",list(range(r)),J,(t,D-t-v,v),c,flush=True)
            raise SystemExit
        if (r,s,g,v)==(8,0,16,4):
            t=(min(supp)+max(supp))//2
            print("original coefficient (t,u,v), value:",(t,D-t-v,v),p[t])
    print("seconds",round(monotonic()-start,3),flush=True)

for s,g in product((0,1),(0,8,16)):
    run(8,s,g)
```
