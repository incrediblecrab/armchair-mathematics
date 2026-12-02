```python
from math import comb
from fractions import Fraction
from functools import lru_cache
import sympy as sp

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def lin(terms,d):
    v=[0]*(d+1)
    for a,p in terms:
        for i,z in enumerate(p):
            v[i]+=a*z
    return tuple(v)

@lru_cache(None)
def tq(p,s):
    return lin((((-1)**(s+i)*C(s-i,i),(0,)*i+p)
                for i in range(s//2+1)),len(p)-1+s//2)

@lru_cache(None)
def boolean(s):
    if s==0:
        return (1,)
    return lin(((-C(s,i),tq(boolean(i),s-i)) for i in range(s)),s//2)

@lru_cache(None)
def circuit(b,k):
    s=b-1+k
    return lin([(-(C(b+k,h)-b*C(k,h-b+1)-C(k,h-b)),tq(boolean(h),s-h))
                for h in range(s)]
               +[(-C(k,j),tq(circuit(b,j),k-j)) for j in range(k)],s//2)

@lru_cache(None)
def basis(r):
    d=(r-1)//2
    D={}
    for b in range(3,r+1):
        ps=[]
        for k in range(r-b+1):
            s=r-b-k
            terms=[(1,tq(circuit(b,k),s)),(-b,tq(boolean(b-1+k),s))]
            if s:
                terms.append((-1,tq(boolean(b+k),s-1)))
            ps.append(lin(terms,d))
        D[b]=ps
    return [tq(boolean(i),r-1-i) for i in range(r)],D

def profile(r,n):
    d=(r-1)//2
    us,ds=basis(r)
    return (lin(((C(n,i),p) for i,p in enumerate(us)),d),
            {b:lin(((C(n-b,k),p) for k,p in enumerate(ps)),d) for b,ps in ds.items()})

def vertex(r,n,b):
    U,D=profile(r,n)
    if not b:
        return U
    den=b*C(n-b,r-b)+C(n-b,r-b-1)
    return lin([(den,U),(C(n,r-1),D[b])],len(U)-1)

def newton(r,b):
    degree=2*r-b-1 if b else r-1
    rows=[vertex(r,n,b) for n in range(r+1,r+degree+3)]
    coef=[]
    while len(rows)>1:
        if any(rows[0]):
            coef.append(rows[0])
        rows=[tuple(y-x for x,y in zip(p,q)) for p,q in zip(rows,rows[1:])]
    assert not any(rows[0])
    return coef

# Close the lower ranks with the same all-n simplex, using rational separators.
for r in range(3,7):
    d=(r-1)//2
    vs=[v for b in [0,*range(3,r+1)] for v in newton(r,b)]
    margins=[min(v[0] for v in vs)]
    seps=[]
    if d==2:
        grid=sorted({Fraction(p,q) for p in range(1,21) for q in range(1,51)},
                    key=lambda a:(a.numerator+a.denominator,a.denominator))
        for a in grid:
            p,q=a.numerator,a.denominator
            margin=min(-v[0]*q*q+v[1]*p*q-v[2]*p*p for v in vs)
            if margin>0:
                seps.append(str(-a))
                margins.append(margin)
                break
        assert seps
    margins.append(min(v[-1] for v in vs))
    assert min(margins)>0
    print("r, Newton vectors, finite separators, minimum signed coordinates:",
          r,len(vs),seps,margins)

# A mixed overlapping example. B is the complement of each listed line;
# their pairwise intersections have size <=1 in the rank-three paving dual.
r,n=7,10
E=(1<<n)-1
lines=[(1,2,3,4,5,6),(1,7,8,9),(2,7,10),(3,8,10),(4,9,10)]
blocks=[E^sum(1<<(i-1) for i in L) for L in lines]
assert all((b|c).bit_count()>=r+2 for i,b in enumerate(blocks) for c in blocks[:i])
rk=[min(X.bit_count(),r)-int(X.bit_count()<=r and any(X&B==B for B in blocks))
    for X in range(E+1)]
flats=sorted((X for X in range(E+1) if all(rk[X|1<<j]>rk[X]
              for j in range(n) if not X>>j&1)),key=lambda X:(rk[X],X))
upper={S:[T for T in flats if T!=S and S&T==S] for S in flats}

# Raw Definitions 2.8 and 3.1, without Q, gamma, or the locality formula.
# For fixed S, build chi^rev_ST by propagating mu_SW to each T containing W.
def raw_column():
    H={E:(1,)}
    for S in reversed(flats[:-1]):
        sup=[S,*upper[S]]
        pol={T:[0]*(rk[T]-rk[S]+1) for T in sup}
        h=[0]*(r-rk[S])
        for W in sup:
            d=rk[W]-rk[S]
            mu=1 if W==S else -sum(pol[W])
            pol[W][d]+=mu
            for T in upper[W]:
                pol[T][d]+=mu
            if W==S:
                continue
            assert sum(pol[W])==0
            c=0
            for k in range(d):
                c-=(-1)**d*pol[W][k]
                for j,a in enumerate(H[W]):
                    h[k+j]+=c*a
            assert c==(-1)**d*pol[W][-1]
        H[S]=tuple(h)
    return H[0]

h=raw_column()
U,D=profile(r,n)
g=lin([(1,U)]+[(1,D[B.bit_count()]) for B in blocks],(r-1)//2)
assert h==tuple(sum(a*C(r-1-2*i,j-i) for i,a in enumerate(g)) for j in range(r))
x=sp.symbols('x')
p=sp.Poly.from_list(h[::-1],x)
chain=p.sturm()
def var(signs):
    sg=[v>0 for v in signs if v!=0]
    return sum(a!=b for a,b in zip(sg,sg[1:]))
print("overlap check: block masks, flats by rank:",blocks,
      [sum(rk[F]==i for F in flats) for i in range(r+1)])
print("U, individual D, G, H (ascending):",U,
      {b:D[b] for b in sorted({B.bit_count() for B in blocks})},g,h)
print("packing costs (upper,near):",
      sum(Fraction(C(r+1,b),C(n,b)) for b in map(int.bit_count,blocks)),
      sum(Fraction(b*C(n-b,r-b)+C(n-b,r-b-1),C(n,r-1)) for b in map(int.bit_count,blocks)))
print("gcd degree, constant, Sturm variations at -inf,0,+inf:",
      p.gcd(p.diff()).degree(),p.eval(0),
      [var([(-1)**q.degree()*q.LC() for q in chain]),
       var([q.eval(0) for q in chain]),var([q.LC() for q in chain])])
```
