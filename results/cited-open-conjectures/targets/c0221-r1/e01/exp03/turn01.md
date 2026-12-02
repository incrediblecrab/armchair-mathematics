```python
from functools import cache, reduce
from math import gcd
from time import monotonic

@cache
def basis(x, y, n=4):
    if n == 1:
        return (((x, y),),) if (x+y) % 2 == 0 else ()
    return tuple(((a, b),) + tail
                 for a in range(x+1) for b in range(y+1) if (a+b) % 2 == 0
                 for tail in basis(x-a, y-b, n-1))

def matrix(x, y):
    B = basis(x, y)
    index = {A:i for i,A in enumerate(B)}
    cols, forced = [], {}
    for k in (8, 6, 4, 2):
        for a in range(max(0,k-y), min(k,x)+1):
            b = k-a
            for A in basis(x-a, y-b):
                rows, weights = [], []
                for j,(u,v) in enumerate(A):
                    T = A[:j] + ((u+a,v+b),) + A[j+1:]
                    rows.append(index[T])
                    weights.append(u+v)
                assert rows[0] == max(rows)
                forced.setdefault(rows[0], len(cols))
                cols.append((rows, weights))
    return len(B), cols, forced

def primitive(v):
    if not v:
        return v
    g = reduce(gcd, v.values())
    if abs(g) > 1:
        return {i:a//g for i,a in v.items()}
    return v

def cancel(v, w, p):
    a, b = v[p], w[p]
    g = gcd(a,b)
    a, b = a//g, b//g
    if b != 1:
        v = {i:b*c for i,c in v.items()}
    for i,c in w.items():
        z = v.get(i,0) - a*c
        if z:
            v[i] = z
        else:
            v.pop(i,None)
    return primitive(v)

def entries(col, q):
    rows, weights = col
    return dict(zip(rows, (1+q*h for h in weights)))

def exact_rank(cols, forced, q):
    # Every pivot here is the lexicographically largest target of its column.
    piv = {p:entries(cols[j],q) for p,j in forced.items()}
    used = set(forced.values())
    order = [forced[p] for p in sorted(forced, reverse=True)]
    core = []
    for j,col in enumerate(cols):
        if j in used:
            continue
        v = entries(col,q)
        while v and (p:=max(v)) in piv:
            v = cancel(v,piv[p],p)
        if v:
            core.append((len(v),j,v))
    for _,j,v in sorted(core, key=lambda t:t[:2]):
        while v and (p:=max(v)) in piv:
            v = cancel(v,piv[p],p)
        if v:
            piv[max(v)] = v
            order.append(j)
    assert len(order) == len(piv)
    return len(piv),order

def minor(cols, order, size, prime=65537):
    piv, rows, indices, det = {}, [], [], 1
    for j in order:
        v = entries(cols[j],1)
        while v:
            p = max(v)
            c = v[p]
            if p not in piv:
                inv = pow(c,-1,prime)
                piv[p] = {i:z*inv % prime for i,z in v.items()}
                rows.append(p)
                indices.append(j)
                det = det*c % prime
                break
            for i,z in piv[p].items():
                t = (v.get(i,0)-c*z) % prime
                if t:
                    v[i] = t
                else:
                    v.pop(i,None)
        if len(rows) == size:
            return rows,indices,det

for x,y in [(4,4),(5,3),(5,5),(6,4),(6,6),(7,5)]:
    start = monotonic()
    n, cols, forced = matrix(x,y)
    r0,_ = exact_rank(cols,forced,0)
    r1,order = exact_rank(cols,forced,1)
    print("bidegree", (x,y), "shape", (n,len(cols)), "Q-ranks", (r0,r1),
          "nullities", (n-r0,n-r1), "seconds", round(monotonic()-start,2), flush=True)
    if r1 > r0:
        cert = minor(cols,order,r0+1)
        if cert is None:
            cert = minor(cols,range(len(cols)),r0+1)
        print("minor at 1 (zero-based ordered rows, columns, det mod 65537):", cert,
              flush=True)
        break
```
