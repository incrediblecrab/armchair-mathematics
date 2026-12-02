```python
from itertools import product, accumulate, groupby
from functools import cache
from fractions import Fraction
from collections import Counter
from math import comb
import sympy as sp

S = [{1,2,3}, {3,4,5,6}, {6,7,8,9}, {1,5,9}]
d = tuple(map(len, S))
grid = [(a,a+1,2*a,16*a) for a in d]
hall = [(len(set().union(*(S[i] for i in range(4) if m>>i&1))),
         tuple(i for i in range(4) if not (m>>i&1))) for m in range(16)]

@cache
def rank(u):
    return min(b + sum(u[i] for i in J) for b,J in hall)

# A matching uses at most d_i copies, so d_i encodes a full class of size n_i.
P = sorted((u for u in product(*(range(a+1) for a in d))
            if all(rank(u[:i]+(u[i]+1,)+u[i+1:]) > rank(u)
                   for i in range(4) if u[i] < d[i])), key=lambda u:(rank(u),u))
r = list(map(rank,P))
T = len(P)-1
assert P[0] == (0,0,0,0) and P[T] == d and r[T] == 9
print("flat profiles by rank:", [r.count(k) for k in range(10)], flush=True)

E = [[(j, *(a*(s+1)+b for a,b,s in zip(u,v,d)))
      for j,v in enumerate(P) if i<j and all(a<=b for a,b in zip(u,v))]
     for i,u in enumerate(P)]
tab = {}
for i,s in enumerate(d):
    for n in grid[i]:
        V = [*range(s),n]
        tab[i,n] = [comb(b,a) if a<=b else 0 for a in V for b in V]

def zeta(n):
    a,b,c,e = (tab[i,v] for i,v in enumerate(n))
    return [[(j,a[p]*b[q]*c[s]*e[t]) for j,p,q,s,t in row] for row in E]

def dual(Z):
    # A_uv=Z_uv*(-x)^gap, B_uv=Z_uv*(-1)^gap. The twisted kernel is
    # A^{-1}B. Definition 2.4 gives C H*=A, C=(xA-B)/(x-1).
    # C_uv=Z_uv*(-1)^gap*(1+...+x^gap). Solve just the top column.
    h = [None]*T + [[1]]
    for i in reversed(range(T)):
        D = 9-r[i]
        j,w = Z[i][-1]
        assert j == T
        delta = [(-1)**(D+1)*w] + [0]*D
        for j,w in Z[i][:-1]:
            g = r[j]-r[i]
            w *= (-1)**(g+1)
            for k,v in enumerate(h[j]):
                delta[k] += w*v
                delta[k+g+1] -= w*v
        h[i] = list(accumulate(delta[:-1]))
    return h[0]

def gamma(h):
    a = h.copy()
    g = []
    for k in range(5):
        v = a[k]
        g.append(v)
        for j in range(9-2*k):
            a[k+j] -= v*comb(8-2*k,j)
    assert not any(a)
    return tuple(g)

def flag_check(Z):
    f = [[1]+[0]*((1<<max(0,k-1))-1) for k in r]
    for i in range(1,T):
        bit = 1<<(r[i]-1)
        for j,w in Z[i]:
            for m,v in enumerate(f[i]):
                f[j][bit|m] += w*v
    b = f[T]
    for k in range(8):
        for m in range(256):
            if m>>k&1:
                b[m] -= b[m^(1<<k)]
    return tuple(sum(b[255^s] for s in range(128)
                     if not (s&(s<<1)) and s.bit_count()==k) for k in range(5))

def variations(values):
    signs = [bool(v>0) for v in values if v]
    return sum(a!=b for a,b in zip(signs,signs[1:]))

x = sp.Symbol("x")
def certificate(h):
    k = next(i for i,v in enumerate(h) if v)
    q = sp.Poly.from_list(h[k:][::-1],x,domain=sp.QQ).sqf_part()
    seq = q.sturm()
    return (k, q.degree(), variations((-1)**s.degree()*s.LC() for s in seq),
            variations(s.nth(0) for s in seq))

hist, G, bad = Counter(), {}, []
for n in product(*grid):
    Z = zeta(n)
    h = dual(Z)
    G[n] = gamma(h)
    key = certificate(h)
    hist[key] += 1
    k,degree,left,right = key
    deficit = degree-(left-right)
    if deficit or n in (d,tuple(16*a for a in d)):
        assert flag_check(Z) == G[n]
        print("tuple",n,"H* ascending",h,"gamma ascending",G[n],"Sturm",key,flush=True)
    if deficit:
        bad.append(n)

print("tuples",len(G),"distinct polynomials",len(set(G.values())),
      "Sturm histogram (zero order, squarefree degree, V(-inf), V(0))",dict(hist),
      "failures",bad,flush=True)

# Look for common rational separators, certified by integer evaluations.
points = {-Fraction(a,b) for a in range(1,13) for b in range(1,65)}
points |= {-Fraction(1,2**k) for k in range(7,17)}
points |= {-Fraction(2**k) for k in range(4,13)}
uniform = []
for t in sorted(points):
    p,q = t.as_integer_ratio()
    w = [p**i*q**(4-i) for i in range(5)]
    vals = [sum(a*b for a,b in zip(g,w)) for g in G.values()]
    if min(vals)>0 or max(vals)<0:
        uniform.append((1 if min(vals)>0 else -1,t,min(vals),max(vals)))
for _,run in groupby(uniform,key=lambda a:a[0]):
    print("common sign, point, min/max q^4 G(p/q):",
          min(run,key=lambda a:(abs(a[1].numerator)+a[1].denominator,a[1].denominator)))
```
