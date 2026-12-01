```python
from collections import Counter
from functools import cache
from itertools import accumulate
from sympy import Poly, symbols

# First verify every parent flat, not just the top, at (q,d,r,k)=(2,2,4,2).
mul = ((0,0,0,0), (0,1,2,3), (0,2,3,1), (0,3,1,2))
def scale(v, t):
    return sum(mul[t][(v >> (2*i)) & 3] << (2*i) for i in range(4))

U = set(range(16))
R = {sum(((v >> i) & 1) << (2*i) for i in range(4)) for v in range(16)}
points = {min(scale(v,t) for t in (1,2,3)) for v in (U | R) - {0}}
lines = {p: tuple(scale(p,t) for t in range(4)) for p in points}
flats = [frozenset({0})]
seen = set(flats)
for W in flats:
    for p, line in lines.items():
        if p not in W:
            V = frozenset(w ^ v for w in W for v in line)
            if V not in seen:
                seen.add(V)
                flats.append(V)
flats.sort(key=len)

def dim4(W):
    n = (len(W).bit_length()-1)//2
    assert len(W) == 4**n
    return n

rank = list(map(dim4, flats))
def typ(W):
    B = W & U
    b = dim4(B)
    c = len(B & R).bit_length()-1
    assert len(B & R) == 2**c
    return dim4(W)-b, b, c
types = list(map(typ, flats))
below = [[i for i in range(j+1) if flats[i] <= W] for j,W in enumerate(flats)]

@cache
def gb(q,n,j):
    if not 0 <= j <= n:
        return 0
    if j == 0 or j == n:
        return 1
    return gb(q,n-1,j-1) + q**j*gb(q,n-1,j)

@cache
def predicted(a,b,c):
    out = {}
    for u in range(b+1):
        m = min(u,c)
        N = [0]*(m+1)
        for j in reversed(range(m+1)):
            N[j] = gb(2,c,j)*gb(4,b-j,u-j) - sum(
                gb(2,l,j)*N[l] for l in range(j+1,m+1))
            assert N[j] >= 0
            if N[j]:
                for v in range(a+1):
                    out[v,u,j] = N[j]*gb(2,a,v)*2**(v*(c-j))
        assert sum(N) == gb(4,b,u)
    return out

mu, H, F = [], [], []
x = symbols("x")
for j, sub in enumerate(below):
    assert dict(Counter(types[i] for i in sub)) == predicted(*types[j])
    m = {i: -sum(mu[u].get(i,0) for u in sub[:-1]) for i in sub[:-1]}
    m[j] = 1
    mu.append(m)

    # Literal H*(-bar K)=I, with reversed and sign-twisted characteristic kernel.
    h = [0]*rank[j] if j else [1]
    for i in sub[:-1]:
        g = rank[j]-rank[i]
        ker = [0]*(g+1)
        for u in sub:
            if i in mu[u]:
                ker[rank[u]-rank[i]] += (-1)**g * mu[u][i]
        assert sum(ker) == 0
        for t, val in enumerate(accumulate(ker[:-1])):
            for s, w in enumerate(H[i]):
                h[t+s] -= val*w
    H.append(h)

    # Independently solve F*Q=I by type, then compute F*Z.
    p = Poly(int(j == 0), x)
    z = Poly(0, x)
    for T, n in predicted(*types[j]).items():
        g = rank[j]-T[0]-T[1]
        if g:
            f = F[next(i for i in sub if types[i] == T)]
            p -= n*(-1)**g*f*Poly.from_list([1]*(g+1),x)
            z += n*f*Poly((-x)**g,x)
    F.append(p)
    assert (p+z).all_coeffs()[::-1] == h

p = Poly.from_list(H[-1][::-1],x)
seq = p.sturm()
def variation(vals):
    s = [a > 0 for a in map(int,vals) if a]
    return sum(a != b for a,b in zip(s,s[1:]))
print("direct (q,d,r,k)=(2,2,4,2); points:",len(points),
      "flat counts by rank:",sorted(Counter(rank).items()),
      "comparable pairs:",sum(map(len,below)))
print("all parent type counts and all bottom-interval H agree;",
      "top type counts:",sorted(Counter(types).items()))
print("H ascending:",H[-1],"factorization:",p.factor_list(),
      "Sturm variations (-inf,0,+inf):",
      (variation([s.LC().p*(-1)**s.degree() for s in seq]),
       variation([s.eval(0).p for s in seq]),variation([s.LC().p for s in seq])))
```
