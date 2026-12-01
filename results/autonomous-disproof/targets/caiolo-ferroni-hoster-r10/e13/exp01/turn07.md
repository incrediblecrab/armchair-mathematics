```python
from itertools import combinations
from math import comb, factorial
from fractions import Fraction
import sympy as sp

def bits(U):
    while U:
        b = U & -U
        yield b.bit_length()-1
        U -= b

def subs(U):
    W = U
    while True:
        yield W
        if not W:
            break
        W = (W-1) & U

def rk(cols,q):
    basis = {}
    for col in cols:
        v = list(col)
        for i in range(4):
            a = v[i] % q
            if a and i not in basis:
                basis[i] = tuple(z*pow(a,-1,q)%q for z in v)
                break
            if a:
                v = [(z-a*b)%q for z,b in zip(v,basis[i])]
    return len(basis)

def actual(q,A,S):
    a,b,c,d = A
    def col(j,t):
        u,v = (0,1) if t==q else (1,t)
        return ((u,v,0,0),(0,0,u,v),(u,v,u,v),
                (u,v,(a*u+b*v)%q,(c*u+d*v)%q))[j]
    j = max(range(4),key=lambda j:len(S[j]))
    L = tuple(col(j,t) for t in S[j])
    E = tuple(col(i,t) for i in range(4) if i!=j for t in S[i])
    m,e = len(L),len(E)
    n = m+e
    X = 1 << ((factorial(n)<<n).bit_length()+2)
    V = [(-X)**i for i in range(n+1)]
    D = [(-1)**i*((X**(i+1)-1)//(X-1)) for i in range(n+1)]
    small = [sum(1<<j for j in J) for k in range(3) for J in combinations(range(m),k)]
    keys = small+[-k for k in range(3,m+1)]
    # For -k store the SUM over k-subsets, not the value for one subset.
    size = {B:(-B if B<0 else B.bit_count()) for B in keys}
    transitions = {B:tuple((J,1) for J in subs(B)) for B in small}
    for k in range(3,m+1):
        transitions[-k] = tuple((J,comb(m-size[J],k-size[J]))
                                for J in keys if size[J]<=k)
    ranks,rows = [],[]
    flats = 0
    for T in range(1<<e):
        ext = tuple(E[i] for i in bits(T))
        r2 = rk(ext+L[:2],q)
        R = {0:rk(ext,q),**{1<<i:rk(ext+(p,),q) for i,p in enumerate(L)}}
        R.update({B:r2 for B in keys if size[B]>=2})
        ranks.append(R)
        rows.append({})
        prev = list(subs(T))
        dels = [T^(1<<i) for i in bits(T)]
        for B in keys:
            r = R[B]
            if any(ranks[P][B]<r for P in dels):
                continue
            if B>=0 and any(R[B^(1<<i)]<r for i in bits(B)):
                continue
            # For |B|>=3 deleting one arm point preserves its 2-space.
            u = T.bit_count()+size[B]-r
            mult = 1 if B>=0 else comb(m,-B)
            sums = [0]*(u+1)
            for P in prev:
                row = rows[P]
                for J,count in transitions[B]:
                    entry = row.get(J)
                    if entry is not None:
                        v,z = entry
                        assert v<u
                        sums[u-v] += count*z
            rows[T][B] = u,mult*V[u]-sum(d*z for d,z in zip(D,sums) if z)
            flats += mult
    u,H = rows[-1][-m]
    assert u==n-4
    co = []
    for _ in range(u):
        H,z = divmod(H,X)
        co.append(z)
    assert H==0 and co==co[::-1]
    g = []
    for i in range((u-1)//2+1):
        g.append(co[i]-sum(z*comb(u-1-2*j,i-j) for j,z in enumerate(g)))
    return flats,co,tuple(g)

def sturm(co):
    x = sp.Symbol("x")
    f = sp.Poly.from_list(co[::-1],x).sqf_part()
    chain = f.sturm()
    def variations(vals):
        s = [1 if v>0 else -1 for v in vals if v!=0]
        return sum(a!=b for a,b in zip(s,s[1:]))
    return f.degree(),tuple(variations(vals) for vals in (
        [p.LC()*(-1)**p.degree() for p in chain],
        [p.TC() for p in chain],[p.LC() for p in chain]))

def val(g,t):
    return sum(v*(-t.numerator)**i*t.denominator**(len(g)-1-i)
               for i,v in enumerate(g))

T = (0,1,11)
F = tuple(range(12))
cases = [
    ("scalar",(2,0,0,2),(T,T,T,F),97287029765575),
    ("split",(2,0,0,3),(T,T,F,(0,6,11)),98133405066431),
    ("Jordan",(2,1,0,2),(T,T,F,(0,10,11)),98548260913458),
    ("irreducible",(0,2,1,0),(T,T,F,(1,6,8)),98100077852827)]
gs = []
for tag,A,S,lead in cases:
    nf,co,g = actual(11,A,S)
    assert g[-1]==lead
    print(tag,"actual dual flats",nf,"Gamma",g,"H* square-free degree, Sturm",sturm(co),flush=True)
    gs.append(g)

grid = sorted({Fraction(j)*Fraction(2)**k for k in range(-27,13) for j in range(1,16,2)})
runs = []
for t in grid:
    z = [val(g,t) for g in gs]
    if min(z)>0 or max(z)<0:
        s = 1 if min(z)>0 else -1
        if not runs or runs[-1][0]!=s:
            runs.append((s,[]))
        runs[-1][1].append(t)
assert [s for s,_ in runs]==[(-1)**i for i in range(9)]
print("common exact Gamma separators: 0,",
      ", ".join(str(-min(ts,key=lambda t:t.numerator+t.denominator)) for _,ts in runs[1:-1]),
      ", -infinity",flush=True)

S = ((0,1,7),(3,4,5),(2,3,6),tuple(range(8)))
ys = []
for A in [(2,0,0,2),(0,3,1,0)]:
    nf,co,g = actual(7,A,S)
    ys.append(val(g,Fraction(3569,32768)))
    print("matched q=7",A,"actual dual flats",nf,"Gamma",g,"H* Sturm",sturm(co),flush=True)
print("matched irreducible/scalar margin at -3569/32768:",Fraction(ys[1],ys[0]))
```
