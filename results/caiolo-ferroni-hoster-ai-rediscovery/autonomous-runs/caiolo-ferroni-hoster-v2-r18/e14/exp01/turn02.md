```python
from collections import Counter
from functools import cache
from fractions import Fraction
from math import comb

# Flag-free check: act with the actual reduced kernel on functions of flat type.
q = 16
sizes = (5, 2, 2)
def xtime(a):
    return ((a << 1) ^ (19 if a & 8 else 0)) & 15

powers = [1]
for _ in range(14):
    powers.append(xtime(powers[-1]))
assert len(set(powers)) == 15
logs = {v: i for i,v in enumerate(powers)}
def times(a,b):
    return powers[(logs[a]+logs[b]) % 15] if a and b else 0

normals = []
for i,n in enumerate(sizes):
    for a in powers[:n]:
        w = [0]*6
        w[2*i:2*i+2] = [1,a]
        normals.append(tuple(w))

def field_rank(rows):
    piv = {}
    for w in rows:
        w = list(w)
        for i in range(6):
            if w[i] == 0:
                continue
            if i not in piv:
                inv = powers[-logs[w[i]] % 15]
                piv[i] = [times(z,inv) for z in w]
                break
            c = w[i]
            w = [z ^ times(c,t) for z,t in zip(w,piv[i])]
    return len(piv)

cod = [field_rank(w for i,w in enumerate(normals) if J >> i & 1)
       for J in range(512)]
def annihilates(w, v):
    z = 0
    for i,c in enumerate(w):
        if v >> i & 1:
            z ^= c
    return z == 0

zero = frozenset([0])
spaces = {zero}
for i in range(6):
    for v in (1<<i,63^(1<<i)):
        spaces |= {U | frozenset(t^v for t in U) for U in spaces}
masks = {}
for U in spaces:
    J = sum(1<<l for l,w in enumerate(normals) if all(annihilates(w,v) for v in U))
    if J:
        masks[U] = J
bad = [[U for U in masks if len(U) == 1<<d] for d in range(6)]

@cache
def gaussian(n,r):
    if not 0 <= r <= n:
        return 0
    if r in (0,n):
        return 1
    return gaussian(n-1,r-1)+16**r*gaussian(n-1,r)

@cache
def into_good(U,d,e):
    if U is None:
        return gaussian(6-d,e-d)
    return sum((-1)**J.bit_count()*gaussian(6-cod[J]-d,e-d)
               for J in range(512) if J & masks[U] == J)

types = [(d+a,a,d,U) for a in (0,1) for d in range(6-a)
         for U in bad[d]+([None] if d else [])]
types.sort(key=lambda t: t[0])
top = len(types)
rows = [[] for _ in types] + [[]]
for i,(r,a,d,U) in enumerate(types):
    for l,(s,b,e,V) in enumerate(types):
        if r >= s or a > b or d > e:
            continue
        if V is None:
            n = into_good(U,d,e)
        else:
            n = int(U is not None and U <= V)
        if n:
            dq = (e-d) if b == 0 and V is None else 0
            dm = (e-d) if b == 0 and V is not None else 0
            rows[i].append((l,s-r,n,dq,dm))
    rows[i].append((top,6-r,1,0,0))
assert types[0] == (0,0,0,zero)

def inverse_at(Q,m):
    inc = [[(l,p,n*Q**i*m**j) for l,p,n,i,j in row] for row in rows]
    def H(x):
        # R=(K-I)/(x-1) is strictly upper triangular; H*=I+R+...+R^6.
        # Apply K by solving Z(-x)y=Z(-1)v, with no flag formula.
        zrow = [[(l,(-1)**p*n,(-x)**p*n) for l,p,n in row] for row in inc]
        v = [0]*top+[1]
        answer = 0
        for step in range(1,7):
            y = v.copy()
            for i in reversed(range(top)):
                y[i] += sum(a*v[l]-b*y[l] for l,a,b in zrow[i])
            assert all((y[i]-v[i]) % (x-1) == 0 for i in range(top+1))
            v = [(yi-vi)//(x-1) for yi,vi in zip(y,v)]
            answer += v[0]
        return answer
    A = H(0)
    h2, h3 = H(2)-243*A, H(3)-1024*A
    assert (h3-3*h2)%30 == 0
    B = (h3-3*h2)//30
    assert (h2-54*B)%12 == 0
    return A,B,(h2-54*B)//12

table = [
(0,0,0,39585718197505165,5594958831327964),
(0,1,0,668825585472,45358529448),
(0,2,0,65357895,65357895),
(0,3,0,35823,128040),
(0,5,45,690,753),
(1,0,0,44529541447680000,2968590798720000),
(1,1,0,726209003520,0),
(1,2,0,69860208,69860208),
(1,4,2106,17406,6498),
(2,0,0,42522796592640000,4964464028160000),
(2,1,0,714044290848,57729423072),
(2,3,566337,2062119,136968),
(3,0,0,42242158245150000,8204630650290000),
(3,2,1043995989,1191701565,147705576),
(4,1,10698598121742,2405352067122,57940824786),
(5,0,633353968802359122,213532180378666662,13491227833251066)]
A,B,C = [{(r[0],r[1]):r[h] for r in table if r[h]} for h in (2,3,4)]
def ev(f,Q,m):
    return sum(c*Q**i*m**j for (i,j),c in f.items())

# The triangular grid is unisolvent for bivariate polynomials of total degree <=5.
grid = [(16**(i+2),2**j) for i in range(6) for j in range(6-i)]
for Q,m in [(16,1)]+grid:
    assert inverse_at(Q,m) == tuple(ev(f,Q,m) for f in (A,B,C))
print("Independent reduced-kernel inversion agrees at (16,1) and 21 unisolvent points.")

def mul(f,g):
    out = Counter()
    for (i,j),a in f.items():
        for (u,v),b in g.items():
            out[i+u,j+v] += a*b
    return out

D = mul(B,B)
for p,c in mul(A,C).items():
    D[p] -= 4*c
B2 = mul(B,B)

# Single certificate on the whole continuous wedge, not just the field powers:
# Q=16+u, m=(1+Qv)/(1+v); clear (1+v)^N. The edge m=Q uses [v^N].
def wedge(f,N):
    out = Counter()
    for (i,j),c in f.items():
        for l in range(j+1):
            for h in range(N-j+1):
                coef = c*comb(j,l)*comb(N-j,h)
                for s in range(i+l+1):
                    out[s,l+h] += coef*comb(i+l,s)*16**(i+l-s)
    return {p:c for p,c in out.items() if c}

for name,f,N in [('A',A,5),('B',B,5),('C',C,5),('Delta',D,10)]:
    w = wedge(f,N)
    print(name, "support size, least coefficient, edge constant:", len(w),min(w.values()),w[0,N])

wD,wB = wedge(D,10),wedge(B2,10)
assert wD.keys() == wB.keys() and min(wB.values()) > 0
ratio = {p:Fraction(c,wB[p]) for p,c in wD.items()}
for name,fn in [('lower',min),('upper',max)]:
    z = fn(ratio.values())
    print(name, z, "positions", [p for p,v in ratio.items() if v == z],
          "floor(10^9 * bound)", z*10**9//1)
print("endpoint lower bound attained:", min(ratio.values()) == Fraction(ev(D,16,1),ev(B2,16,1)))
```
