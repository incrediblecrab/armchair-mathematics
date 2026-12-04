```python
from collections import defaultdict
from functools import cache
from math import comb, floor, gcd
import sympy as sp

seed = ((0,2),(0,3),(0,4),(0,5),(0,7),(5,7))
arcs = ((1,8),(2,8),(3,6),(3,8),(4,6),(6,8))
powers = (2,2,4,3,5,1)
u = (0,3,-2,-4,-3,-5)
zero = (0,)*6
unit = [tuple(int(i == j) for i in range(6)) for j in range(6)]
def cross(A,B):
    i,j = A
    k,l = B
    return i < k < j < l or k < i < l < j
assert all(not cross(A,B) for A in arcs for B in arcs)

@cache
def P(i,j):
    if i > j:
        return P(j,i)
    if j == i+1 or (i,j) == (0,8):
        return {zero:1}
    if (i,j) in seed:
        return {unit[seed.index((i,j))]:1}
    h = next(h for h,B in enumerate(seed) if cross((i,j),B))
    k,l = seed[h]
    out = defaultdict(int)
    for A,B in ((P(i,k),P(j,l)),(P(i,l),P(j,k))):
        for v,c in A.items():
            for w,d in B.items():
                out[tuple(x+y-t for x,y,t in zip(v,w,unit[h]))] += c*d
    return dict(out)

# Additive encoding; all coordinate ranges here are far smaller than 4096.
def enc(v):
    return sum(x << (12*i) for i,x in enumerate(v))
def mul(A,B):
    out = defaultdict(int)
    for k,c in A.items():
        for l,d in B.items():
            out[k+l] += c*d
    return dict(out)
def weight(v):
    return v[2]+v[5]

F = {0:1}
top = 0
for arc,m in zip(arcs,powers):
    p = P(*arc)
    top += m*max(map(weight,p))
    p = {enc(v):c for v,c in p.items()}
    for _ in range(m):
        F = mul(F,p)
z = [enc(u)+s*enc(unit[4]) for s in (-1,0,1)]
H = top-weight(u)
def residual(arc):
    p = P(*arc)
    v, = [v for v in p if weight(v) == max(map(weight,p))]
    assert p[v] == 1
    gap = min(weight(v)-weight(w) for w in p if w != v)
    return v,gap,{enc(w)-enc(v):c for w,c in p.items() if w != v}
v,g,R = residual((3,8))
w,h,S = residual((4,6))
assert (H,g,h) == (19,1,2)
print("leading exponents, height budget, support size:",v,w,H,len(F))

table = {}
Sk = {0:1}
for k in range(H//h+1):
    Q = Sk
    for j in range((H-h*k)//g+1):
        cs = tuple(sum(c*F.get(t-b,0) for b,c in Q.items()) for t in z)
        if any(cs):
            table[j,k] = cs
        if g*(j+1)+h*k <= H:
            Q = mul(Q,R)
    Sk = mul(Sk,S)

def row(n,m):
    out = [0,0,0]
    for (j,k),cs in table.items():
        a = comb(n,j)*comb(m,k)
        for i in range(3):
            out[i] += a*cs[i]
    return tuple(out)
assert row(0,0) == (1444800,3066600,359000)
ordinary = mul({enc(t):c for t,c in P(3,8).items()},
               {enc(t):c for t,c in P(4,6).items()})
assert row(1,1) == tuple(sum(c*F.get(t+enc(v)+enc(w)-b,0)
                              for b,c in ordinary.items()) for t in z)
print("nonzero binomial-table entries:",len(table))
print("table (j,k,L,M,R):", [(*jk,*cs) for jk,cs in sorted(table.items())])

N = sp.Symbol("N")
def interpolate(values):
    out = sp.Poly(0,N,domain=sp.QQ)
    basis = sp.Poly(1,N,domain=sp.QQ)
    for i in range(len(values)):
        out += values[0]*basis
        values = [b-a for a,b in zip(values,values[1:])]
        basis = (basis*sp.Poly(N-i,N)).mul_ground(sp.Rational(1,i+1))
    return out
bound = max(j+2*k for j,k in table)
values = [row(n,n*n) for n in range(bound+1)]
L,M,Rp = [interpolate(list(col)) for col in zip(*values)]
D = M*M-L*Rp
for n in (bound+1,bound+3):
    assert tuple(p.eval(n) for p in (L,M,Rp)) == row(n,n*n)
content,factors = sp.factor_list(D)
print("degrees L,M,R,D:",*[p.degree() for p in (L,M,Rp,D)])
print("D factorization: content; (degree,multiplicity,leading coefficient):",
      content,[(p.degree(),m,p.LC()) for p,m in factors])
intervals = D.intervals(eps=sp.Rational(1,100))
print("all real root isolators with multiplicities:",intervals)
candidates = {1}
for (a,b),m in intervals:
    candidates.update(i for i in range(floor(a)-1,floor(b)+3) if i >= 1)
bad = sorted(i for i in candidates if D.eval(i)<0)
print("negative integer witness, or none by isolation:",bad[:1])
for n in sorted({0,1,2,10,100,*bad[:1]}):
    l,m,r = row(n,n*n)
    print("N, triple, determinant, ratio:",n,(l,m,r),m*m-l*r,sp.Rational(m*m,l*r))
print("limiting ratio:",sp.limit((M*M).as_expr()/(L*Rp).as_expr(),N,sp.oo))
```
