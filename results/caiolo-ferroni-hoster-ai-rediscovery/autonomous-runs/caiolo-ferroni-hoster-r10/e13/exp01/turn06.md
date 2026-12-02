```python
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import comb, factorial
import sympy as sp

# Independent DH*=V inversion on the actual cyclic subsets of each
# extremizer. No incidence weights, single-swap formula, or LP is used.
def submasks(U):
    W = U
    while True:
        yield W
        if not W:
            break
        W = (W-1) & U

def indices(U):
    while U:
        b = U & -U
        yield b.bit_length()-1
        U -= b

def field_rank(cols,q):
    basis = {}
    for v in cols:
        v = list(v)
        for j in range(4):
            c = v[j] % q
            if c:
                if j not in basis:
                    z = pow(c,-1,q)
                    basis[j] = tuple(a*z % q for a in v)
                    break
                v = [(a-c*b) % q for a,b in zip(v,basis[j])]
    return len(basis)

def actual(q,A,supports):
    a,b,c,d = A
    def column(j,t):
        u,v = (0,1) if t==q else (1,t)
        return ((u,v,0,0),(0,0,u,v),(u,v,u,v),
                (u,v,(a*u+b*v)%q,(c*u+d*v)%q))[j]
    big = max(range(4),key=lambda j:len(supports[j]))
    arm = tuple(column(big,t) for t in supports[big])
    ext = tuple(column(j,t) for j in range(4) if j!=big for t in supports[j])
    m,e = len(arm),len(ext)
    n = m+e
    N = 1<<e
    w = (factorial(n)<<n).bit_length()+2
    X = 1<<w
    V = [(-X)**i for i in range(n+1)]
    D = [(-1)**i*((X**(i+1)-1)//(X-1)) for i in range(n+1)]
    small_masks = [sum(1<<j for j in J) for k in range(3)
                   for J in combinations(range(m),k)]
    subB = {B:tuple(submasks(B)) for B in small_masks}
    subT = [tuple(submasks(T)) for T in range(N)]
    ranks = []
    for T in range(N):
        cols = tuple(ext[j] for j in indices(T))
        r = {0:field_rank(cols,q),-1:field_rank(cols+arm[:2],q)}
        r.update({1<<i:field_rank(cols+(p,),q) for i,p in enumerate(arm)})
        ranks.append(r)
    def rk(T,B):
        return ranks[T][B if B.bit_count()<2 else -1]

    small = [{} for T in range(N)]
    aggregate = [[defaultdict(int) for b in range(m+1)] for T in range(N)]
    flats = 0
    for T in range(N):
        t = T.bit_count()
        removals = [T^(1<<j) for j in indices(T)]
        for B in small_masks:
            b = B.bit_count()
            r = rk(T,B)
            if (any(rk(P,B)<r for P in removals) or
                any(rk(T,B^(1<<j))<r for j in indices(B))):
                continue
            v = t+b-r
            sums = [0]*(v+1)
            for P in subT[T]:
                for J in subB[B]:
                    entry = small[P].get(J)
                    if entry is not None:
                        u,h = entry
                        assert u<v
                        sums[v-u] += h
            h = V[v]-sum(d*z for d,z in zip(D,sums) if z)
            small[T][B] = v,h
            aggregate[T][b][v] += h
            flats += 1

        # For b>=3, every b-subset spans the support even after one
        # arm-point deletion. Its cyclicity therefore depends on T,b only.
        # A fixed j-subset lies in exactly C(m-j,b-j) of these b-subsets.
        r = ranks[T][-1]
        if any(ranks[P][-1]<r for P in removals):
            continue
        for b in range(3,m+1):
            v = t+b-r
            sums = [0]*(v+1)
            mult = [comb(m-j,b-j) for j in range(b+1)]
            for P in subT[T]:
                for j in range(b+1-(P==T)):
                    for u,h in aggregate[P][j].items():
                        assert u<v
                        sums[v-u] += mult[j]*h
            aggregate[T][b][v] = comb(m,b)*V[v]-sum(
                d*z for d,z in zip(D,sums) if z)
            flats += comb(m,b)
    packed = aggregate[-1][m][n-4]
    co = []
    for _ in range(n-4):
        packed,z = divmod(packed,X)
        co.append(z)
    assert packed==0 and co==co[::-1]
    d = n-5
    g = []
    for i in range(d//2+1):
        g.append(co[i]-sum(z*comb(d-2*j,i-j) for j,z in enumerate(g)))
    return flats,tuple(co),tuple(g)

x = sp.Symbol("x")
def sturm(co):
    f = sp.Poly.from_list(list(reversed(co)),gens=x)
    sq = f.sqf_part()
    chain = sq.sturm()
    def variations(values):
        signs = [1 if z>0 else -1 for z in values if z!=0]
        return sum(a!=b for a,b in zip(signs,signs[1:]))
    return sq.degree(), (
        variations([p.LC()*(-1)**p.degree() for p in chain]),
        variations([p.TC() for p in chain]),
        variations([p.LC() for p in chain]))

full = tuple(range(12))
T = (0,1,11)
cases = [
    ("scalar",(2,0,0,2),(T,T,T,full),97287029765575),
    ("split",(2,0,0,3),(T,T,full,(0,6,11)),98133405066431),
    ("Jordan",(2,1,0,2),(T,T,full,(0,10,11)),98548260913458),
    ("irreducible",(0,2,1,0),(T,T,full,(1,6,8)),98100077852827)]
polys = []
for tag,A,S,lead in cases:
    nf,co,g = actual(11,A,S)
    assert g[-1]==lead
    cert = sturm(co)
    print("q=11 actual extremizer",tag,"dual flats",nf,"Gamma",g,
          "H* square-free degree and variations",cert,flush=True)
    polys.append(g)

# Give small exact common separators for these four actual polynomials.
def homogeneous(g,t):
    a,b = -t.numerator,t.denominator
    return sum(v*a**i*b**(len(g)-1-i) for i,v in enumerate(g))

grid = sorted({Fraction(j)*Fraction(2)**e for e in range(-27,12)
               for j in range(1,16,2)})
runs = []
for t in grid:
    values = [homogeneous(g,t) for g in polys]
    if min(values)>0 or max(values)<0:
        sign = 1 if min(values)>0 else -1
        if not runs or runs[-1][0]!=sign:
            runs.append((sign,[]))
        runs[-1][1].append(t)
assert len(runs)==9 and all(sign==(-1)**i for i,(sign,_) in enumerate(runs))
cuts = [min(run,key=lambda t:(t.numerator+t.denominator,t.denominator))
        for _,run in runs[1:-1]]
print("q=11 common Gamma cuts: 0,",", ".join(str(-t) for t in cuts),", -infinity")

# Strongest observed matched deterioration relative to scalar.
S = ((0,1,7),(3,4,5),(2,3,6),tuple(range(8)))
ys = []
for tag,A in [("scalar",(2,0,0,2)),("irreducible",(0,3,1,0))]:
    nf,co,g = actual(7,A,S)
    ys.append(homogeneous(g,Fraction(3569,32768)))
    print("q=7 matched",tag,"dual flats",nf,"Gamma",g,
          "H* square-free degree and variations",sturm(co),flush=True)
print("q=7 actual matched ratio at -3569/32768",Fraction(ys[1],ys[0]))
```
