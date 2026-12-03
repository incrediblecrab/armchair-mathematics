```python
from functools import cache
from fractions import Fraction
from itertools import product
import sympy as sp

A,B,C,D,E,F = x = sp.symbols("A B C D E F")
seed = dict(zip(((0,2),(2,4),(4,6),(0,6),(0,4),(6,8)), x))
target = ((1,5),(5,7),(1,7),(0,7),(1,3),(3,5))
@cache
def p(i,j):
    if j-i in (1,8):
        return sp.Integer(1)
    if (i,j) in seed:
        return seed[i,j]
    for (u,v),z in seed.items():
        if i<u<j<v or u<i<v<j:
            a,b,c,d = sorted((i,j,u,v))
            return sp.cancel((p(a,b)*p(c,d)+p(a,d)*p(b,c))/z)
    raise AssertionError((i,j))

N = (A*C+(B+E)*(E+D), F*(E+D)+C*(1+D),
     A*F*E+(1+D)*(A*C+D*(B+E)), 1+D, A+B+E, C*(A+E)+B*(E+D))
den = []
for ij,n in zip(target,N):
    t = sp.cancel(n/p(*ij))
    ex, = sp.Poly(t,*x).monoms()
    assert t == sp.prod(z**i for z,i in zip(x,ex))
    den.append(ex)
print("Ptolemy denominator exponents (A,B,C,D,E,F):",den,flush=True)

# The low digit is E, so sorting packs complete E-rows contiguously.
order = (A,B,C,F,D,E)
rad = 64
def pack(v):
    k = 0
    for i in v:
        assert 0 <= i < rad
        k = rad*k+i
    return k
def unpack(k):
    v = []
    for _ in order:
        k,i = divmod(k,rad)
        v.append(i)
    assert not k
    return tuple(reversed(v))
def terms(n):
    return [(pack(v),int(c)) for v,c in sp.Poly(n,*order).terms()]
fac = list(map(terms,N))
def mul(poly,small):
    out = {}
    for h,v in small:
        for k,w in poly.items():
            t = k+h
            out[t] = out.get(t,0)+w*v
    return out
def monomial(ns,fs=fac):
    P = {0:1}
    for r,f in zip(ns,fs):
        for _ in range(r):
            P = mul(P,f)
    return P
def row(P,k):
    lo = k-k%rad
    return [(j,P[lo+j]) for j in range(rad) if lo+j in P]
base = (1,1,1,2,0,0)
anchor = pack((1,1,1,1,2,1))
partial = list(map(terms,(A*C+B*E,F*D+C,D*B+A*F*E,1+D)))
print("anchor subtotal/full:",row(monomial(base,partial),anchor),row(monomial(base),anchor),flush=True)

def certificate(ns,P,k):
    a,b,c,f,d,e = unpack(k)
    shift = [sum(n*t[i] for n,t in zip(ns,den)) for i in range(6)]
    return dict(powers=ns, Laurent_midpoint=tuple(s-t for s,t in zip((a,b,c,d,e,f),shift)),
                Laurent_row=[(q-shift[4],w) for q,w in row(P,k)])

# Two minima: unrestricted, and only translated copies of the obstructing
# midpoint whose two endpoint choices survive in this particular fiber.
def scan(nvar,degree,require_last_pair=False):
    totals = [0,0,0,0]   # monomials, nonempty rows, interior triples, marked triples
    best = [None,None]
    def record(which,L,M,R,ns,P,k):
        old = best[which]
        if old is None or M*M*old[1] < L*R*old[0]:
            best[which] = (M*M,L*R,certificate(ns,P,k))
    def visit(ns,P,first,left):
        if not require_last_pair or any(ns[4:]):
            totals[0] += 1
            prev = -rad-1
            L = M = 0
            for k in sorted(P):
                R = P[k]
                if k//rad != prev//rad:
                    totals[1] += 1
                    L = M = 0
                elif k != prev+1:
                    raise RuntimeError(("internal zero",certificate(ns,P,k)))
                elif L:
                    totals[2] += 1
                    record(0,L,M,R,ns,P,k-1)
                    if M*M < L*R:
                        raise RuntimeError(("midpoint deficit",certificate(ns,P,k-1)))
                prev,L,M = k,M,R
            if all(s>=b for s,b in zip(ns,base)):
                rest = monomial(tuple(s-b for s,b in zip(ns,base)))
                for t in rest:
                    k = t+anchor
                    totals[3] += 1
                    record(1,P[k-1],P[k],P[k+1],ns,P,k)
        if left:
            for j in range(first,nvar):
                new = list(ns)
                new[j] += 1
                visit(tuple(new),mul(P,fac[j]),j,left-1)
    visit((0,)*6,{0:1},0,degree)
    print("scan",nvar,degree,require_last_pair,"counts",totals,flush=True)
    for label,b in zip(("all","obstruction-marked"),best):
        if b:
            print(label,"min ratio",Fraction(b[0],b[1]),b[2],flush=True)

scan(4,9)
scan(6,7,require_last_pair=True)
```
