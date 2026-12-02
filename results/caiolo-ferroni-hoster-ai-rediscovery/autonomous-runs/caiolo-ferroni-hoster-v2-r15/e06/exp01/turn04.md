```python
from functools import cache
from itertools import permutations, combinations, groupby
from collections import Counter
from math import comb, gcd
from time import monotonic

clock = monotonic()
def bits(s):
    while s:
        b = s & -s
        yield b
        s ^= b

def lin(cols,s):
    z = 0
    for b in bits(s):
        z ^= cols[b.bit_length()-1]
    return z

@cache
def extend(W,v):
    b = 1 << (v-1)
    if W & b:
        return W
    return W | b | sum(1 << ((v^u.bit_length())-1) for u in bits(W))

def dim(W):
    return (W.bit_count()+1).bit_length()-1

ALL = 32767
span = [0]*32768
for m in range(1,32768):
    b = m & -m
    span[m] = extend(span[m^b],b.bit_length())
rk = list(map(dim,span))
spaces = set(span)
below = {W:tuple(V for V in spaces if not V & ~W) for W in spaces}
perms = [tuple(1<<(lin(g,v)-1) for v in range(1,16))
         for g in permutations(range(1,16),4)
         if rk[sum(1<<(v-1) for v in g)]==4]
assert len(perms)==20160

def image(p,m):
    return sum(p[b.bit_length()-1] for b in bits(m))

def reps(T,h):
    pts = [b.bit_length() for b in bits(T)]
    cyc = [s for s in range(1<<len(pts)) if not lin(pts,s)]
    ex = [i for i,v in enumerate(pts) if span[T & ((1<<(v-1))-1)] & (1<<(v-1))]
    a = range(1,1<<len(ex))
    forms = ((i,) for i in a) if h==1 else ((i,j) for i,j in combinations(a,2) if j<(i^j))
    stab = [p for p in perms if image(p,T)==T]
    acts = [tuple(1<<pts.index(p[v-1].bit_length()) for v in pts) for p in stab]
    seen = set()
    result = []
    for rows in forms:
        off = [0]*len(pts)
        for j,i in enumerate(ex):
            off[i] = sum(((a>>j)&1)<<k for k,a in enumerate(rows))
        D = tuple(s for s in cyc if not lin(off,s))
        if D in seen:
            continue
        same,orb = [],set()
        for p,a in zip(stab,acts):
            d = tuple(sorted(image(a,s) for s in D))
            orb.add(d)
            if d==D:
                same.append(p)
        assert not orb & seen
        seen |= orb
        U = ALL^T
        ys = set()
        m = U
        while m:
            ys.add(m)
            m = (m-1)&U
        while ys:
            y = min(ys)
            yo = {image(p,y) for p in same}
            ys -= yo
            result.append((tuple(off),y,len(yo)*len(orb)))
    assert sum(n for _,_,n in result)==len(seen)*((1<<(15-len(pts)))-1)
    return result

@cache
def gauss(n,j):
    if not 0<=j<=n: return 0
    if not j or j==n: return 1
    return gauss(n-1,j-1)+(gauss(n-1,j)<<j)

@cache
def slices(y,t):
    return tuple((y&W,t&W,rk[W]) for W in below[span[y|t]] if span[(y|t)&W]==W)

B = 1<<144
A = [(-1)**i*((B**(i+1)-1)//(B-1)) for i in range(14)]
V = [(-B)**i for i in range(14)]

def evaluator(T,off):
    lift = [(b,b.bit_length() | (v<<4)) for b,v in zip(bits(T),off)]
    ss = {0}
    for _,v in lift:
        ss |= {extend(W,v) for W in ss}
    height = {}
    for W in ss:
        t = sum(b for b,v in lift if W & (1<<(v-1)))
        assert t not in height
        height[t] = dim(W)-rk[t]
    flats = sorted(height,key=int.bit_count,reverse=True)
    under = {t:tuple(s for s in flats if s!=t and not s & ~t) for t in flats}

    @cache
    def mult(t,w,k,j):
        # The exact hit set is a flat of the lifted thin restriction.
        # Invert "contains s" counts on that small lattice, not on all subsets.
        ordered = (t,)+under[t]
        N = {s:gauss(k-height[s],j-height[s]) << ((w-rk[s])*(k-j)) for s in ordered}
        out = []
        for s in ordered:
            n = N[s]
            assert n>=0
            if n:
                out.append((s,n))
                for u in under[s]:
                    N[u] -= n
        return tuple(out)

    @cache
    def calc(y,t,k):
        r = rk[y|t]+k
        if not r: return (1,1,1,1)
        L0,L1 = [0]*r,[0]*r
        for yp,tp,w in slices(y,t):
            for j in range(min(k,r-1-w)+1):
                i = w+j
                for s,n in mult(tp,w,k,j):
                    if rk[yp|s]!=w: continue
                    f0,f1,_,_ = calc(yp,s,j)
                    L0[i] += n*f0
                    L1[i] += n*f1
        def polys(L):
            f = -sum(c*A[r-i] for i,c in enumerate(L))
            return f,f+sum(c*V[r-i] for i,c in enumerate(L))
        f1,h1 = polys(L1)
        f0,h0 = polys(L0) if y or k==height[t] else (0,0)
        return f0,f1,h0,h1

    def gammas(y,r):
        assert rk[T|y]==4
        for H in calc(y,T,r-4)[2:]:
            p = []
            for _ in range(r):
                H,c = divmod(H,B)
                p.append(c)
            assert not H and p==p[::-1] and p[0]>0
            g = []
            for i in range((r+1)//2):
                g.append(p[i]-sum(c*comb(r-1-2*j,i-j) for j,c in enumerate(g)))
            assert min(g)>=0
            yield tuple(g)
    def clear():
        calc.cache_clear()
        mult.cache_clear()
    return gammas,clear

def prim(a):
    while a and not a[-1]: a.pop()
    d = gcd(*a)
    return [v//d for v in a]

def sturm(g):
    a = prim(list(g))
    b = prim([i*a[i] for i in range(1,len(a))])
    S = [a]
    while b:
        S.append(b)
        while len(a)>=len(b):
            c,k = a[-1]*(1 if b[-1]>0 else -1),len(a)-len(b)
            a = [abs(b[-1])*v for v in a]
            for i,v in enumerate(b): a[k+i] -= c*v
            a = prim(a)
        a,b = b,[-v for v in a]
    if len(S[-1])!=1:
        import sympy as sp
        t = sp.Symbol("t")
        p = sp.Poly.from_list(list(reversed(g)),t,domain=sp.QQ).sqf_part()
        return sturm(tuple(map(int,reversed(p.clear_denoms(convert=True)[1].all_coeffs()))))
    def var(a):
        s = [v>0 for v in a if v]
        return sum(u!=v for u,v in zip(s,s[1:]))
    return len(S[0])-1,var([f[-1]*(-1)**(len(f)-1) for f in S]),var([f[0] for f in S]),var([f[-1] for f in S])

sample = (0,0,1,0,2,0,0)
ev,clear = evaluator(127,sample)
assert next(ev(128,9))==(200424,17962755,166603603,250584321,33757532)
clear()

for T,h in ((431,2),(446,1),(446,2),(1016,1),(1016,2)):
    rows = reps(T,h)
    certs = Counter()
    seen = set()
    nrows = 0
    for off,group in groupby(rows,key=lambda a:a[0]):
        ev,clear = evaluator(T,off)
        for _,y,n in group:
            for r in (9,11,13):
                for ret,g in enumerate(ev(y,r)):
                    c = sturm(g)
                    certs[r,c] += 1
                    seen.add((r,tuple(z//gcd(*g) for z in g)))
                    if c!=((r-1)//2,(r-1)//2,0,0):
                        print("inspect",T,off,y,r,ret,g,c,flush=True)
                        raise SystemExit
            nrows += 1
            if monotonic()-clock>265:
                print("partial",T,h,nrows,len(rows),certs,flush=True)
                raise SystemExit
        clear()
    print("complete",T,h,"orbits",nrows,"labeled",sum(n for _,_,n in rows),
          "distinct primitive",len(seen),"certs",sorted(certs.items()),
          "elapsed",round(monotonic()-clock,1),flush=True)
```
