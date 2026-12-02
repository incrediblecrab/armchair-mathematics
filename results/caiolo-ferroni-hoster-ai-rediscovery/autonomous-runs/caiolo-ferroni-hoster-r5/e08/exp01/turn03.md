```python
from functools import cache
from itertools import permutations, product
from math import comb, factorial
from collections import Counter
import sympy as sp
import time

start = time.monotonic()
x, u = sp.symbols("x u")
legs = (3, 12, 48, 192)
circuits = {legs[i] | legs[j] for i in range(4) for j in range(i)} - {240}
R = [min(4, b.bit_count()) - (b in circuits) for b in range(256)]

@cache
def bits(b):
    return tuple(i for i in range(b.bit_length()) if b >> i & 1)

@cache
def proper(b):
    a = b
    out = []
    while a:
        a = (a-1) & b
        out.append(a)
    return tuple(out)

group = []
for ab in permutations((0, 1)):
    for cd in permutations((2, 3)):
        for f in product(range(2), repeat=4):
            p = tuple(2*j+(v^f[i]) for i,j in enumerate(ab+cd) for v in range(2))
            group.append(tuple(sum(1 << p[i] for i in bits(m)) for m in range(256)))
assert all({g[b] for b in circuits} == circuits for g in group)
reps = [m for m in range(256) if m == min(g[m] for g in group)]
closure = [sum(1 << i for i in range(8) if R[b | (1 << i)] == R[b]) for b in range(256)]
coloops = [sum(1 << i for i in bits(b) if R[b ^ (1 << i)] < R[b]) for b in range(256)]

@cache
def gamma(m,n):
    c = tuple(1+(m>>i&1) for i in range(8))
    assert all(v > h for v,h in zip(n,c))
    sz = [sum(c[i] for i in bits(b)) for b in range(256)]
    rank = [a+b for a,b in zip(sz,R)]
    r = rank[-1]
    K = r*(sum(n).bit_length()+1)+2
    Q = 1 << K
    free = sum(1 << i for i in range(8) if n[i] == c[i]+1)
    atoms = [tuple(comb(v,j) for j in range(h+1)) for v,h in zip(n,c)]
    def reduced(b):
        e = coloops[b] & free
        return b ^ e, sz[e]+e.bit_count()

    @cache
    def rows(b):
        cnt = {}
        for a in proper(b):
            w = [1]
            for i in bits(b ^ a):
                hi = c[i]-(closure[a]>>i&1)
                z = [0]*(len(w)+hi)
                for j,v in enumerate(atoms[i][:hi+1]):
                    for t,h in enumerate(w):
                        z[j+t] += v*h
                w = z
            core,off = reduced(a)
            for t,h in enumerate(w,off):
                cnt[core,t] = cnt.get((core,t),0)+h
        return tuple((a,t,v) for (a,t),v in cnt.items())

    @cache
    def fh(b,k):
        s = rank[b]+k
        if not s:
            return 1,1
        V = [0]*s
        for j in range(k+1):
            C = comb(k,j)
            for a,t,v in rows(b):
                V[rank[a]+t+j] += C*v*fh(a,t+j)[0]
            if j < k:
                V[rank[b]+j] += C*fh(b,j)[0]
        T = U = 0
        for d in range(1,s+1):
            v = (-1 if d&1 else 1)*V[s-d]
            T += v
            U += v << (K*d)
        h, rem = divmod(T-U,Q-1)
        assert not rem and h > 0
        return h-U,h

    h = fh(*reduced(255))[1]
    H = tuple((h >> (K*j)) & (Q-1) for j in range(r))
    assert h >> (K*r) == 0 and H == H[::-1]
    g = []
    for j in range((r-1)//2+1):
        g.append(H[j]-sum(a*comb(r-1-2*i,j-i) for i,a in enumerate(g)))
    mu = 0
    for b in range(256):
        if R[b] == 4:
            v = (-1)**b.bit_count()
            for i in range(8):
                v *= comb(n[i]-(b>>i&1),c[i])
            mu += v
    assert g[0] == mu and min(g) > 0
    rows.cache_clear()
    fh.cache_clear()
    return tuple(g)

def poly(g):
    return sp.Poly.from_list(g[::-1],x,domain=sp.ZZ)

def disc(g):
    C,f = poly(g).primitive()
    return int(f.discriminant())*int(C)**(2*f.degree()-2)

def interpolate(vals):
    L = len(vals)-1
    dif = vals
    basis = [1]
    out = [0]*(L+1)
    for k in range(L+1):
        a = dif[0]*(factorial(L)//factorial(k))
        for j,b in enumerate(basis):
            out[j] += a*b
        dif = [v-w for w,v in zip(dif,dif[1:])]
        basis = [v-k*w for v,w in zip([0]+basis,basis+[0])]
    return sp.Poly.from_list(out[::-1],u,domain=sp.ZZ)

def nonnegative_roots(f):
    assert not f.is_zero
    if f.TC() > 0 and min(f.all_coeffs()) >= 0:
        return []
    return [ab for ab,mult in f.intervals(inf=0,eps=sp.Rational(1,8))]

@cache
def rootcount(g):
    sf = poly(g).sqf_part()
    return sf.degree(), int(sf.count_roots(-sp.oo,0))

def sweep(A,B):
    d = len(A)-1
    assert min(B) >= 0
    at = lambda v: tuple(a+v*b for a,b in zip(A,B))
    L = 2*d-2
    D = interpolate([disc(at(v)) for v in range(L+1)])
    assert D.eval(L+1) == factorial(L)*disc(at(L+1))
    D = D.primitive()[1]
    lc = sp.Poly(B[-1]*u+A[-1],u,domain=sp.ZZ)
    crit = nonnegative_roots(D) + nonnegative_roots(lc)
    tests = {0}
    for lo,hi in crit:
        tests.update(range(max(0,int(sp.floor(lo))-1),int(sp.ceiling(hi))+2))
    bad = []
    for v in sorted(tests):
        k,neg = rootcount(at(v))
        if k != neg:
            bad.append((v+2,at(v),k,neg))
    return (D.degree(),min(D.all_coeffs())>0,len(crit),len(tests)),bad

def marks(m):
    stab = [g for g in group if g[m] == m]
    return [j for j in range(8) if not m>>j&1 and
            1<<j == min(g[1<<j] for g in stab)]

def incpage(n,j,k):
    return tuple(v+k*(i==j) for i,v in enumerate(n))

print("Vamos, profiles",len(reps),"marked baseline orbits",sum(map(lambda m:len(marks(m)),reps)),flush=True)
hist = Counter()
for m in reps:
    for inc in ((0,1,5,32) if m in (15,23) else (0,)):
        n = tuple(2+(1+inc)*(m>>i&1) for i in range(8))
        A = gamma(m,n)
        if m == 255:
            print("all thresholds two, no rays; baseline sf degree, negative roots",rootcount(A),flush=True)
        for j in marks(m):
            B = tuple(b-a for a,b in zip(A,gamma(m,incpage(n,j,1))))
            result,bad = sweep(A,B)
            hist[(inc==0,)+result] += 1
            if bad:
                print("FOR INDEPENDENT INVERSE",m,n,j,bad,flush=True)
            if inc==32 and j==marks(m)[0]:
                assert gamma(m,incpage(n,j,11)) == tuple(a+11*b for a,b in zip(A,B))
                print("matched ray",m,"page",j,"A",A,"B",B,"disc summary",result,flush=True)
print("hist keys: (minimal other sizes, discriminant degree, all coefficients positive,"
      " nonnegative critical roots, integer samples)",sorted(hist.items()))
print("rays",sum(hist.values()),"gamma evaluations",gamma.cache_info().misses,
      "seconds",round(time.monotonic()-start,2))
```
