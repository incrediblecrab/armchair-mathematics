```python
from math import comb, gcd
from functools import cache, reduce
from itertools import chain
from time import monotonic
from collections import Counter
import numpy as np
import sympy as sp
from sympy.polys.domains import ZZ
from sympy.polys.euclidtools import dup_discriminant

start = monotonic()
t = sp.Symbol("t")
D = 9

def zero(*shape):
    return np.zeros(shape, dtype=object)

unit = zero(D)
unit[0] = 1
S = [unit, unit]
for e in range(2, 18):
    p = S[-1].copy()
    p[1:] -= S[-2][:-1]
    S.append(p)

def mul(P, b):
    out = P*b[0]
    for j in range(1, D):
        if b[j]:
            out[..., j:] += b[j]*P[..., :-j]
    return out

@cache
def engine(q):
    @cache
    def G(i,j):
        return 1 if j in (0,i) else G(i-1,j-1)+q**j*G(i-1,j)

    @cache
    def F(i,b):
        if i+b == 0:
            return unit
        return sum((G(i,u)*comb(b,v)*step(u,v,i+b-u-v,False)
                    for u in range(i+1) for v in range(b+1) if u+v<i+b),
                   zero(D))

    @cache
    def step(i,b,e,final):
        return (-1)**(e+1)*mul(F(i,b),S[e-int(final)])

    @cache
    def R(a,s,j):
        B = zero(a+s,D)
        for i in range(a+1):
            for p in range(a+s-i):
                for v in range(j+1):
                    B[p] += G(a,i)*comb(j,v)*step(i,p+v,a+s+j-i-p-v,False)
        for v in range(j):
            B += (-1)**(j-v+1)*comb(j,v)*mul(R(a,s,v),S[j-v])
        return B

    @cache
    def raw(a,s,h):
        r = a+s+h
        A = zero(a+s,a+h,D)
        for i in range(a):
            b = a-i-1
            for k in range(s+b+1):
                for l in range(h+b-max(0,k-s)+1):
                    A[k,l] += G(a,i)*step(i,k+l,r-i-k-l,True)
        for k in range(s):
            for l in range(h):
                A[k,l] += step(a,k+l,s+h-k-l,True)
            A[k] += (-1)**(s-k+1)*mul(R(a,h,k),S[s-k-1])
        for l in range(h):
            A[:,l,:] += (-1)**(h-l+1)*mul(R(a,s,l),S[h-l-1])
        return A

    def rows(a,s,h,n):
        A = raw(a,s,h) if s<=h else raw(a,h,s).transpose(1,0,2)
        B = sum(comb(n,k)*A[k] for k in range(min(n+1,len(A))))
        V = [sum(comb(h+1,j)*B[l+j] for j in range(min(h+2,len(B)-l)))
             for l in range(len(B))]
        d = (a+s+h-1)//2
        assert all(not any(v[d+1:]) for v in V)
        V = [list(map(int,v[:d+1])) for v in V]
        while not any(V[-1]):
            V.pop()
        g = reduce(gcd,chain.from_iterable(V))
        return [[c//g for c in v] for v in V],g
    return rows

def sturm0(p):
    P = sp.Poly.from_list(p[::-1],t,domain=sp.QQ)
    seq = P.sturm()
    def variations(v):
        w = [s for s in v if s]
        return sum(a!=b for a,b in zip(w,w[1:]))
    return (P.sqf_part().degree(),
            variations([int(sp.sign(f.LC()))*(-1)**f.degree() for f in seq]),
            variations([int(sp.sign(f.TC())) for f in seq]),
            variations([int(sp.sign(f.LC())) for f in seq]))

def disc(v):
    assert v[-1] > 0
    g = reduce(gcd,v)
    f = [ZZ(c//g) for c in reversed(v)]
    return int(dup_discriminant(f,ZZ))*g**(2*len(v)-4)

def primitive(p):
    g = reduce(gcd,p)
    assert g
    return [c//g for c in p]

def power_from_newton(v):
    # Positive clearing of denominators: the result has exactly the same signs.
    while len(v)>1 and not v[-1]:
        v.pop()
    p, den = [v[-1]], 1
    for i in range(len(v)-2,-1,-1):
        den *= i+1
        p = [v[i]*den-i*p[0]]+[x-i*y for x,y in zip(p,p[1:])]+[p[-1]]
    return primitive(p)

def interpolate(y):
    v = []
    while y:
        v.append(y[0])
        y = [b-a for a,b in zip(y,y[1:])]
    return power_from_newton(v)

def evalint(p,u):
    v = 0
    for c in reversed(p):
        v = v*u+c
    return v

def plus_one(p):
    # Horner translation by 1, using additions only.
    v = p[:]
    for i in range(len(v)-2,-1,-1):
        for j in range(i,len(v)-1):
            v[j] += v[j+1]
    return v

def positive(p,depth=0):
    # Exact Descartes exclusion on [0,infinity). Splits below use
    # z=b(1+w) and z=b/(1+w); together they cover the whole half-line.
    if p[0]<=0 or p[-1]<=0:
        return None
    if min(p)>=0:
        return 1
    if depth==5:
        return None
    d = len(p)-1
    k = (p[0].bit_length()-p[-1].bit_length())//d
    u = [c << (k*j if k>=0 else -k*(d-j)) for j,c in enumerate(p)]
    if sum(u)<=0:
        return None
    right = positive(primitive(plus_one(u)),depth+1)
    if right is None:
        return None
    left = positive(primitive(plus_one(u[::-1])),depth+1)
    return None if left is None else left+right

def test(case):
    a,s,h,q,n = case
    V,g = engine(q)(a,s,h,n)
    k,d = len(V)-1,len(V[0])-1
    st = sturm0(V[0])
    assert st == (d,d,0,0), (case,st,V[0])
    # Full degree and nonzero discriminant at z=0 certify generic
    # square-freeness over Q(z). We use Gamma/g itself as representative:
    # no monic denominators to specialize, and content zeros are caught by LC.
    N = (2*d-2)*k
    W = [v[:] for v in V]
    vals = []
    for z in range(N+3):
        vals.append(disc(W[0]))
        for j in range(k):
            W[j] = [x+y for x,y in zip(W[j],W[j+1])]
    P = interpolate(vals[:N+1])
    for z in (N+1,N+2):
        assert evalint(P,z)*vals[0] == P[0]*vals[z]
    lc = power_from_newton([v[-1] for v in V])
    tc = power_from_newton([v[0] for v in V])
    leaves = tuple(positive(p) for p in (P,lc,tc))
    return (k,d,len(P)-1,leaves,st,g,V[0],sum(c<0 for c in P))

def missed(q,a,s,h,e):
    if q==3:
        return a>=14 or (a==13 and (s,h) in ((1,1),(1,2)))
    if q==5:
        return a>=12 or (a==11 and (s,h) in ((1,1),(1,2),(2,1),(1,3)))
    if q==7:
        return (a>=12 or (a==11 and (s,h)!=(5,1))
                or (a==10 and s+h<=3))
    return a>=11 or (a==10 and (s+h<=4 or ((s,h)==(1,4) and e!=8)))

cases = [(a,s,h,q,s+e) for q in (3,5,7,9) for a in range(1,16)
         for s in range(1,17-a) for h in range(1,18-a-s)
         for e in (1,2,4,8) if 9<=a+s+h<=17 and missed(q,a,s,h,e)]
assert Counter(c[3] for c in cases)=={3:24,5:96,7:148,9:167}
pilot = [(13,1,1,3,2),(15,1,1,9,9),(11,1,1,5,2),(10,1,1,7,2)]
ordered = pilot+[c for c in cases if c not in pilot]
ok, todo, degrees = Counter(), [], Counter()
for idx,c in enumerate(ordered):
    if monotonic()-start>252:
        print("Time checkpoint: next case",c,"untested",len(ordered)-idx,flush=True)
        break
    k,d,b,leaves,st,g,v,neg = test(c)
    if None in leaves:
        todo.append(c)
    else:
        ok[c[3]] += 1
    degrees[(d,b)] += 1
    if idx<4:
        print("pilot",c,"deg_z Gamma, deg_t, deg_z disc", (k,d,b),
              "Descartes leaves (disc,LC,TC)",leaves,"negative disc coefficients",neg,
              "sfdeg,V(-inf),V(0),V(+inf)",st,
              "common scalar",g,"Gamma(m=h+1)/scalar",v,flush=True)
    if idx<4 or (idx+1)%25==0:
        print("processed",idx+1,"certified",dict(ok),"need isolation",len(todo),
              "seconds",round(monotonic()-start,1),flush=True)
print("certified by field",dict(ok),"remaining tested requiring isolation",todo,
      "degree histogram",dict(degrees),flush=True)
```
