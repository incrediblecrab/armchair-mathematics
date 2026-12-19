```python
from math import comb
from functools import cache
from itertools import combinations_with_replacement
from collections import Counter

@cache
def column(q, h):
    a = comb(q + h, q)
    return a, (a * h // (q + h) if h else 0)

def transitions(src, r, cap):
    x, y, z = src
    for v in range((y+r) % 2, min(cap, y+r)+1, 2):
        j = (y+r-v)//2
        if j > r:
            continue
        for w in range((z+r) % 2, min(cap-v, z+r)+1, 2):
            k = (z+r-w)//2
            i = r-j-k
            u = x+r-2*i
            if i < 0 or u < 0:
                continue
            a, e = column(u, i)
            b, f = column(v, j)
            c, g = column(w, k)
            mult = a*b*c - a*f*g - b*e*g - c*e*f - 2*e*f*g
            assert mult >= 0
            if mult:
                yield (u,v,w), mult

@cache
def raw(src, suffix, d, parity):
    cap = 2*d + 2*parity
    if not suffix:
        _, y, z = src
        return tuple(int(y == 2*j+parity and y+z == cap) for j in range(d+1))
    out = [0]*(d+1)
    for dst, mult in transitions(src, suffix[0], cap):
        for j, val in enumerate(raw(dst, suffix[1:], d, parity)):
            out[j] += mult*val
    return tuple(out)

assert raw((1,0,0), (2,2), 2, 0) == (1,10,1)
assert raw((1,0,0), (2,2), 1, 0) == (3,3)

def states(cap):
    return [(a,b,c) for a in range(cap//2+1)
            for b in range(cap//2-a+1)
            for c in range((cap//2-a-b)//2+1)]

def gamma(co):
    d = len(co)-1
    assert tuple(co) == tuple(reversed(co))
    g = []
    for j in range(d//2+1):
        g.append(co[j]-sum(v*comb(d-2*k,j-k) for k,v in enumerate(g)))
    return tuple(g)

def row(h, suffix, d):
    a,b,c = h
    co = [0]*(d+1)
    for k in range(a+1):
        for s in range(b+1):
            mul = (-1)**(a-k)*comb(a,k)*comb(b,s)
            src = (k, 2*(s+c), 2*(b-s+c))
            for j,val in enumerate(raw(src,suffix,d,1)):
                co[j] += mul*val
    return gamma(co)

def newton(values):
    out = []
    while values:
        out.append(values[0])
        values = [b-a for a,b in zip(values,values[1:])]
    return out

def mixed(h,k):
    a,b,c = h
    A,B,C = k
    return b*B-2*(a*C+A*c)

H = states(12)
V = [[row(h,(13+2*n,1,2,1),5) for n in range(39)] for h in H]
print("basis states",len(H),"zero rows",sum(not any(any(g) for g in r) for r in V))
rowdegrees = Counter()
for r in V:
    for s in zip(*r):
        nf = newton(list(s))
        assert not any(nf[19:])
        rowdegrees[max((i for i,x in enumerate(nf) if x), default=-1)] += 1
print("individual gamma-coordinate degrees",sorted(rowdegrees.items()))

counts, polys, degrees = Counter(), Counter(), Counter()
bad, ambiguous = [], []
for h,k in combinations_with_replacement(range(len(H)),2):
    vals = [mixed(a,b) for a,b in zip(V[h],V[k])]
    dif = newton(vals)
    assert not any(dif[37:])
    dif = dif[:37]
    counts.update((x>0)-(x<0) for x in dif)
    degrees[max((i for i,x in enumerate(dif) if x),default=-1)] += 1
    if min(vals)<0:
        n = next(n for n,v in enumerate(vals) if v<0)
        bad.append((H[h],H[k],n,vals[n],V[h][n],V[k][n]))
        polys["negative sample"] += 1
    elif min(dif)<0:
        ambiguous.append((H[h],H[k],min(dif)))
        polys["negative difference only"] += 1
    else:
        polys["identically zero" if not any(dif) else "Newton nonnegative"] += 1
print("mixed polynomial classes",dict(polys),"Newton coefficient signs",dict(counts))
print("mixed polynomial degrees",sorted(degrees.items()))
print("first negative mixed samples",bad[:8])
print("first unresolved mixed entries",ambiguous[:5])
for n in (0,1,36):
    word = (13+2*n,1,2,1)
    co = raw((1,0,0),word,5,1)
    g = gamma(co)
    assert g == tuple(x+y for x,y in zip(V[H.index((0,0,0))][n],V[H.index((1,0,0))][n]))
    print("actual word",word,"i",sum(word)//2-5,"slice",co,"gamma",g,"discriminant",mixed(g,g))
```
