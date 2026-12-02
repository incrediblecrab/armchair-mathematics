```python
from functools import cache
from itertools import permutations, combinations
from collections import Counter
from math import comb, gcd
from time import monotonic

start = monotonic()
def bits(m):
    while m:
        b = m & -m
        yield b
        m ^= b

@cache
def subs(m):
    a = m
    out = []
    while a:
        out.append(a)
        a = (a-1) & m
    return tuple(out+[0])

def lin(cols,s):
    a = 0
    for b in bits(s):
        a ^= cols[b.bit_length()-1]
    return a

@cache
def extend(W,v):
    if (W >> (v-1)) & 1:
        return W
    return W | (1<<(v-1)) | sum(1<<((v^b.bit_length())-1) for b in bits(W))

span = [0]*32768
for m in range(1,32768):
    b = m & -m
    span[m] = extend(span[m^b],b.bit_length())
rk = [(s.bit_count()+1).bit_length()-1 for s in span]
spaces = sorted(set(span), key=lambda s:(rk[s],s))
below = {W:tuple(V for V in spaces if not V & ~W) for W in spaces}
ALL = 32767
GL = [g for g in permutations(range(1,16),4) if rk[sum(1<<(v-1) for v in g)]==4]
assert len(GL)==20160
perms = [tuple(1<<(lin(g,v)-1) for v in range(1,16)) for g in GL]

def image(p,m):
    return sum(p[b.bit_length()-1] for b in bits(m))

def thinreps(size):
    unseen = {m for m in range(ALL+1) if m.bit_count()==size and rk[m]==4}
    while unseen:
        T = min(unseen)
        O = {image(p,T) for p in perms}
        unseen -= O
        yield T,len(O)

def orbitrows(T,h,stab):
    tb = list(bits(T))
    pts = [b.bit_length() for b in tb]
    cyc = [s for s in range(1<<len(tb)) if not lin(pts,s)]
    ex = [i for i in range(len(tb)) if rk[sum(tb[:i])]==rk[sum(tb[:i+1])]]
    forms = range(1,1<<len(ex))
    rowsets = ((a,) for a in forms) if h==1 else (
        (a,b) for a,b in combinations(forms,2) if b < (a^b))
    Doff = {}
    for rows in rowsets:
        off = [0]*len(tb)
        for j,i in enumerate(ex):
            off[i] = sum(((a>>j)&1)<<irow for irow,a in enumerate(rows))
        D = tuple(s for s in cyc if not lin(off,s))
        assert D not in Doff and len(D)==2**(len(ex)-h)
        Doff[D] = tuple(off)
    actions = [tuple(1<<tb.index(p[v-1]) for v in pts) for p in stab]
    out = []
    U = ALL ^ T
    done = set()
    for D,off in Doff.items():
        if D in done:
            continue
        same = []
        orb = set()
        for p,a in zip(stab,actions):
            d = tuple(sorted(image(a,s) for s in D))
            orb.add(d)
            if d==D:
                same.append(p)
        assert not done & orb
        done |= orb
        yy = set(subs(U))-{0}
        while yy:
            y = min(yy)
            o = {image(p,y) for p in same}
            yy -= o
            out.append((off,y,len(o)*len(orb)))
    assert done==set(Doff)
    assert sum(n for of,y,n in out)==len(Doff)*((1<<U.bit_count())-1)
    return out

@cache
def gauss(n,j):
    if j<0 or j>n: return 0
    if j==0 or j==n: return 1
    return gauss(n-1,j-1)+(gauss(n-1,j)<<j)

@cache
def slices(y,t):
    return tuple((y&W,t&W,rk[W]) for W in below[span[y|t]]
                 if span[(y|t)&W]==W)

# Integer evaluation packs the nonnegative coefficients of H. In rank <=13,
# the number of ambient maximal flags is <2^(13*14/2). Each flag gives
# <=2^13 subchains, and each product of geometric sums has l1 norm <=2^13.
B = 1<<144
A = [(-1)**i*((B**(i+1)-1)//(B-1)) for i in range(14)]
V = [(-B)**i for i in range(14)]

def evaluator(T,off):
    lifts = {b:b.bit_length() | (a<<4) for b,a in zip(bits(T),off)}
    height = {}
    for s in subs(T):
        bas = {}
        for b in bits(s):
            a = lifts[b]
            while a and a.bit_length() in bas:
                a ^= bas[a.bit_length()]
            if a: bas[a.bit_length()] = a
        height[s] = len(bas)-rk[s]

    @cache
    def mult(t,w,k,j):
        N = {s:gauss(k-height[s],j-height[s]) << ((w-rk[s])*(k-j))
             for s in subs(t)}
        for b in bits(t):
            for s in subs(t^b):
                N[s] -= N[s|b]
        assert min(N.values())>=0
        return tuple((s,n) for s,n in N.items() if n)

    @cache
    def calc(y,t,k,ret):
        r = rk[y|t]+k
        if not r: return 1,1
        L = [0]*r
        for yp,tp,w in slices(y,t):
            for j in range(min(k,r-1-w)+1):
                for s,n in mult(tp,w,k,j):
                    if rk[yp|s]==w and (ret or yp or j==height[s]):
                        L[w+j] += n*calc(yp,s,j,ret)[0]
        F = -sum(a*A[r-i] for i,a in enumerate(L))
        H = F+sum(a*V[r-i] for i,a in enumerate(L))
        return F,H

    def gamma(y,r,ret):
        assert rk[T|y]==4
        H = calc(y,T,r-4,ret)[1]
        P = []
        for i in range(r):
            H,c = divmod(H,B)
            P.append(c)
        assert not H and P==P[::-1] and P[0]
        g = []
        for i in range((r+1)//2):
            g.append(P[i]-sum(c*comb(r-1-2*j,i-j) for j,c in enumerate(g)))
        assert min(g)>=0
        return tuple(g)

    def clear():
        mult.cache_clear()
        calc.cache_clear()
    return gamma,clear

def primitive(f):
    while f and not f[-1]: f.pop()
    d = gcd(*f)
    return [a//d for a in f]

def sturm(g):
    a = primitive(list(g))
    b = primitive([i*a[i] for i in range(1,len(a))])
    seq = [a]
    while b:
        seq.append(b)
        while len(a)>=len(b):
            c = a[-1]*(1 if b[-1]>0 else -1)
            k = len(a)-len(b)
            a = [abs(b[-1])*u for u in a]
            for j,v in enumerate(b): a[j+k] -= c*v
            a = primitive(a)
        a,b = b,[-u for u in a]
    if len(seq[-1])!=1:
        import sympy as sp
        t = sp.Symbol("t")
        p = sp.Poly.from_list(list(reversed(g)),t,domain=sp.QQ).sqf_part()
        return sturm(tuple(reversed(p.clear_denoms(convert=True)[1].all_coeffs())))
    def variations(q):
        q = [v>0 for v in q if v]
        return sum(u!=v for u,v in zip(q,q[1:]))
    return (len(seq[0])-1,variations([f[-1]*(-1)**(len(f)-1) for f in seq]),
            variations([f[0] for f in seq]),variations([f[-1] for f in seq]))

def batch(T,h,stab):
    rows = orbitrows(T,h,stab)
    certs = Counter()
    unique = set()
    last = None
    for index,(off,y,n) in enumerate(rows):
        if off!=last:
            if last is not None: clear()
            ev,clear = evaluator(T,off)
            last = off
        for ret in (0,1):
            for r in (9,11,13):
                g = ev(y,r,ret)
                c = sturm(g)
                certs[(r,c)] += 1
                d = (r-1)//2
                unique.add((r,tuple(v//gcd(*g) for v in g)))
                if c!=(d,d,0,0):
                    print("EXCEPTION",T,h,y,off,r,ret,g,c,flush=True)
                    raise SystemExit
                if T==127 and index==0 and r==9 and ret==0:
                    print("sample",T,h,y,off,g,c,flush=True)
        if monotonic()-start>265:
            print("PARTIAL",T,h,index+1,len(rows),certs,flush=True)
            raise SystemExit
    clear()
    print("DONE T,h",T,h,"orbits",len(rows),"labeled pairs",sum(n for _,_,n in rows),
          "distinct primitive polys",len(unique),"certificates",sorted(certs.items()),
          "elapsed",round(monotonic()-start,1),flush=True)

for T,orb in [(127,15),*thinreps(6)]:
    stab = [p for p in perms if image(p,T)==T]
    assert len(stab)*orb==20160
    for h in (1,2): batch(T,h,stab)
print("FANO AND SIZE SIX COMPLETE",flush=True)
print("size seven plan",list(thinreps(7)),flush=True)
for T,orb in thinreps(7):
    stab = [p for p in perms if image(p,T)==T]
    for h in (1,2): batch(T,h,stab)
```
