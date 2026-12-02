```python
from collections import Counter
from functools import lru_cache, reduce
from itertools import combinations
from math import comb, gcd, prod
from fractions import Fraction
import sympy as sp

# Complete the split search: 2^L,5^a,3^b,5^(L-a), including a=0.
# The midpoint and a=L were already tested in turn 1.
ij = [(i,j) for i in range(11) for j in range(11-i)]
index = {pair:k for k,pair in enumerate(ij)}
unit = [int(pair == (0,0)) for pair in ij]
s = sp.Symbol("s")

@lru_cache(None)
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

@lru_cache(None)
def kernel(N,r):
    K = [[] for _ in ij]
    for src,(i,j) in enumerate(ij):
        x,y = 2*i+(N+1)%2, 2*j+N%2
        z = N+1-x-y
        if z < 0:
            continue
        for h in range(r+1):
            for v in range(r-h+1):
                w = r-h-v
                xx,yy = x+r-2*h,y+r-2*v
                if min(xx,yy,z+r-2*w)<0 or xx+yy>21:
                    continue
                A,B,D = x+v+w,y+h+w,z+h+v
                u0,v0,w0 = C(A,h),C(B,v),C(D,w)
                u1,v1,w1 = C(A-1,h-1),C(B-1,v-1),C(D-1,w-1)
                coeff = (u0*v0*w0-u1*v1*w0-u1*v0*w1-u0*v1*w1-2*u1*v1*w1)
                assert coeff >= 0
                if coeff:
                    K[src].append((index[xx//2,yy//2],coeff))
    return K

def step(f,N,r):
    g = [0]*len(ij)
    for value,edges in zip(f,kernel(N,r)):
        if value:
            for j,w in edges:
                g[j] += value*w
    return g

def repeat(f,N,r,count):
    for k in range(count):
        f = step(f,N+k*r,r)
    return f

def variations(signs):
    signs = [z for z in signs if z]
    return sum(a != b for a,b in zip(signs,signs[1:]))

def sturm(g):
    q = sp.Poly.from_list([(-1)**j*v for j,v in enumerate(g)],s,domain=sp.ZZ)
    f = q.sqf_part()
    sf = f.degree()
    zero = int(f.TC()==0)
    if zero:
        f = f.exquo(sp.Poly(s,s,domain=sp.ZZ))
    chain = [f]
    if f.degree():
        chain.append(f.diff())
        while chain[-1].degree():
            b = chain[-1]
            r = -chain[-2].prem(b if b.LC()>0 else -b)
            assert not r.is_zero
            chain.append(r.primitive()[1])
    vm = variations([sp.sign(b.LC())*(-1)**b.degree() for b in chain])
    vz = variations([sp.sign(b.TC()) for b in chain])
    vp = variations([sp.sign(b.LC()) for b in chain])
    return sf,zero,vm,vz,vp

subsets = {n:[I for h in range(1,n+1) for I in combinations(range(n),h)] for n in (4,5)}

def floorlog(x,y):
    k = x.bit_length()-y.bit_length()
    return k-int((x < y<<k) if k>=0 else (x<<-k < y))

def test(f,L,a,b,i,stats,extrema):
    N = 7*L+3*b
    d = N//2-i
    m = d//2
    c = [f[index[i,j]] for j in range(9)]
    assert c[0] > 0
    g = []
    for j in range(min(m,8)+1):
        g.append(c[j]-sum(g[k]*C(d-2*k,j-k) for k in range(j)))
    if m <= 8:
        assert all(c[j]==sum(v*C(d-2*k,j-k) for k,v in enumerate(g)) for j in range(9))
        sf,z,vm,vz,vp = sturm(g)
        if z+vz-vp != sf:
            print("STURM FAILURE", (L,a,b,i), d, g, (sf,z,vm,vz,vp), flush=True)
            raise SystemExit
        stats.update({"Sturm rows":1,"sum m":m,"distinct positive":vz-vp,
                      "roots at zero":z,"simple P degrees":d if sf==m and z==0 else 0})
        return
    stats["Hankel rows"] += 1
    content = reduce(gcd,g)
    g = [v//content for v in g]
    base = g[0]
    A = [1]+[(-1)**k*g[k]*base**(k-1) for k in range(1,9)]
    p = [m]
    for k in range(1,9):
        p.append(-k*A[k]-sum(A[j]*p[k-j] for j in range(1,k)))
    for shift,n in ((0,5),(1,4)):
        @lru_cache(None)
        def det(rows,cols):
            h = len(rows)
            x = rows[-1]+shift
            if h == 1:
                return p[x+cols[0]]
            if h == 2:
                y = rows[0]+shift
                j,k = cols
                return p[y+j]*p[x+k]-p[y+k]*p[x+j]
            return sum((-1 if (h-1+j)&1 else 1)*p[x+k]*
                       det(rows[:-1],cols[:j]+cols[j+1:]) for j,k in enumerate(cols))

        for I in subsets[n]:
            v = det(I,I)
            if v < 0:
                print("NEGATIVE MINOR", (L,a,b,i), (N,d,m), shift,I,
                      Fraction(v,base**(2*sum(I)+shift*len(I))),c,flush=True)
                raise SystemExit
            stats["positive minors" if v else "zero minors"] += 1
            if (L,a,b,i,shift,I)==(4,1,4,0,0,(0,1)):
                print("asymmetric checkpoint, L,a,b,i=4,1,4,0; m, det H[0,1]:",
                      m,Fraction(v,base**2),flush=True)
            if len(I)==n and v:
                e = floorlog(v,prod(p[2*j+shift] for j in I))
                for sign in (-1,1):
                    key = (shift,sign)
                    if key not in extrema or sign*e > sign*extrema[key][0]:
                        extrema[key] = (e,(a,b,i))
        det.cache_clear()

total = Counter()
for L in (4,8,16,32):
    stats = Counter()
    extrema = {}
    prefix = repeat(unit,0,2,L)
    for a in range(L):
        N0 = 2*L+5*a
        if a != L//2:
            mid = prefix
            for b in range(1,L+1):
                mid = step(mid,N0+3*(b-1),3)
                f = repeat(mid,N0+3*b,5,L-a)
                for i in range(3):
                    test(f,L,a,b,i,stats,extrema)
        prefix = step(prefix,N0,5)
        if L==32 and (a+1)%4==0:
            print("L=32 through a =",a,dict(stats),flush=True)
    total.update(stats)
    print("L =",L,dict(stats),"extreme floor(log2(normalized full minor)), with (a,b,i):",
          extrema,flush=True)
print("ADDITIONAL TOTAL",dict(total),flush=True)
```
