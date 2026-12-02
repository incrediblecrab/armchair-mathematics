```python
from pathlib import Path
from tempfile import mkdtemp

work = Path(mkdtemp(prefix="dual_chow_lifts_", dir="."))
source = r'''
from functools import cache
from itertools import combinations
from math import comb, gcd
from collections import Counter
import sympy as sp

def bits(m):
    while m:
        b = m & -m
        yield b
        m ^= b

def subs(m):
    s = m
    while True:
        yield s
        if not s:
            break
        s = (s-1) & m

def mask(points):
    return sum(1 << (v-1) for v in points)

def lin(g,v):
    a = 0
    for b in bits(v):
        a ^= g[b.bit_length()-1]
    return a

@cache
def extend(W,v):
    if W & (1 << (v-1)):
        return W
    return W | mask([v] + [v ^ b.bit_length() for b in bits(W)])

span = [0]*32768
for m in range(1,32768):
    b = m & -m
    span[m] = extend(span[m^b], b.bit_length())
rank = [(s.bit_count()+1).bit_length()-1 for s in span]
spaces = sorted(set(span), key=lambda s:(rank[s],s))
below = {W:tuple(V for V in spaces if not V & ~W) for W in spaces}

def codes(T,h):
    pts = [b.bit_length() for b in bits(T)]
    W = 0
    extra = []
    for i,v in enumerate(pts):
        nxt = extend(W,v)
        if W == nxt:
            extra.append(i)
        W = nxt
    cyc = [s for s in range(1<<len(pts)) if lin(pts,s)==0]
    forms = range(1,1<<len(extra))
    rows = ((a,) for a in forms) if h==1 else (
        (a,b) for a,b in combinations(forms,2) if b < (a^b))
    result = {}
    for pair in rows:
        offs = [0]*len(pts)
        for j,i in enumerate(extra):
            offs[i] = sum(((a>>j)&1)<<irow for irow,a in enumerate(pair))
        D = tuple(s for s in cyc if not lin(offs,s))
        assert len(D) == 1<<(len(extra)-h) and D not in result
        result[D] = tuple(offs)
    return result

def orbit_reps(T,h,gens):
    pts = [b.bit_length() for b in bits(T)]
    C = codes(T,h)
    U = 32767 ^ T
    maps = []
    for g in gens:
        pv = {b:1<<(lin(g,b.bit_length())-1) for b in bits(32767)}
        pm = {s:sum(pv[b] for b in bits(s)) for s in subs(U)}
        pg = [1<<pts.index(lin(g,v)) for v in pts]
        pd = {D:tuple(sorted(lin(pg,s) for s in D)) for D in C}
        maps.append((pm,pd))
    seen = set()
    reps = []
    for D,off in C.items():
        for y in sorted(subs(U)):
            if not y or (y,D) in seen:
                continue
            orbit = {(y,D)}
            todo = [(y,D)]
            while todo:
                a,b = todo.pop()
                for pm,pd in maps:
                    pair = (pm[a],pd[b])
                    if pair not in orbit:
                        orbit.add(pair)
                        todo.append(pair)
            seen.update(orbit)
            reps.append((y,off,len(orbit)))
    assert len(seen)==len(C)*((1<<U.bit_count())-1)
    return reps

@cache
def gauss(n,j):
    if j<0 or j>n:
        return 0
    if j==0 or j==n:
        return 1
    return gauss(n-1,j-1) + (1<<j)*gauss(n-1,j)

@cache
def slices(y,t):
    # Only W spanned by the projected ground set of its section can be a flat span.
    return tuple((y&W,t&W,rank[W]) for W in below[span[y|t]]
                 if span[(y|t)&W]==W)

@cache
def sublist(t):
    return tuple(subs(t))

def evaluator(T,off):
    pts = [b.bit_length() for b in bits(T)]
    lifts = {1<<(v-1):v | (o<<4) for v,o in zip(pts,off)}
    height = {}
    for s in sublist(T):
        bas = {}
        for b in bits(s):
            a = lifts[b]
            while a and a.bit_length() in bas:
                a ^= bas[a.bit_length()]
            if a:
                bas[a.bit_length()] = a
        height[s] = len(bas)-rank[s]

    @cache
    def multiplicities(t,w,k,j):
        # Before inclusion-exclusion, require all specified singletons but allow more.
        N = {s:gauss(k-height[s],j-height[s]) << ((w-rank[s])*(k-j))
             for s in sublist(t)}
        for b in bits(t):
            for s in sublist(t^b):
                N[s] -= N[s|b]
        assert min(N.values()) >= 0
        return tuple((s,n) for s,n in N.items() if n)

    @cache
    def calculate(y,t,k,retain):
        wtop = rank[y|t]
        r = wtop+k
        assert height[t]<=k and (retain or y or k==height[t])
        if r==0:
            return ((1,), (1,))
        byrank = [[0]*(i+1) for i in range(r)]
        for yp,tp,w in slices(y,t):
            for j in range(min(k,r-1-w)+1):
                acc = byrank[w+j]
                for s,n in multiplicities(tp,w,k,j):
                    if rank[yp|s]!=w or (not retain and not yp and j!=height[s]):
                        continue
                    f = calculate(yp,s,j,retain)[0]
                    for i,c in enumerate(f):
                        acc[i] += n*c
        # F=A^{-1}, H=FV. Invert the bottom row by F A=I.
        F = [0]*(r+1)
        Vsum = [0]*(r+1)
        for i,p in enumerate(byrank):
            g = r-i
            sign = (-1)**g
            for a,c in enumerate(p):
                c *= sign
                Vsum[a+g] += c
                for l in range(a,a+g+1):
                    F[l] -= c
        H = tuple(a+b for a,b in zip(F,Vsum))
        assert H[-1]==0 and H[:-1]==H[-2::-1] and H[0]>0
        return tuple(F),H[:-1]

    def gamma(y,k,retain):
        H = calculate(y,T,k,retain)[1]
        n = len(H)-1
        g = []
        for i in range(n//2+1):
            g.append(H[i]-sum(c*comb(n-2*j,i-j) for j,c in enumerate(g)))
        assert all(c>=0 for c in g)
        return tuple(g)
    return gamma

def sturm(g):
    t = sp.Symbol('t')
    p = sp.Poly.from_list(list(reversed(g)),t,domain=sp.QQ)
    s = p.sqf_part()
    seq = s.sturm()
    signs = lambda v:[int(sp.sign(a)) for a in v if a]
    def var(v):
        z = signs(v)
        return sum(a!=b for a,b in zip(z,z[1:]))
    return (s.degree(),var([q.LC()*(-1)**q.degree() for q in seq]),
            var([q.nth(0) for q in seq]),var([q.LC() for q in seq]))

FANO = mask(range(1,8))
FGEN = [(2,4,1,8),(3,2,4,8),(1,2,4,9)]
'''
(work / "lift.py").write_text(source)
import sys, time
sys.path.insert(0,str(work))
from lift import *
print("WORK",str(work),flush=True)
for h in (1,2):
    tick = time.monotonic()
    reps = orbit_reps(FANO,h,FGEN)
    print("codimension",h,"codes",len(codes(FANO,h)),"pair orbits",len(reps),
          "labeled pairs",sum(n for _,_,n in reps),flush=True)
    y,off,_ = reps[0]
    ev = evaluator(FANO,off)
    for retain in (False,True):
        for r in (9,11,13):
            g = ev(y,r-4,retain)
            print("sample",h,y,off,r,int(retain),g,sturm(g),flush=True)
    print("seconds",round(time.monotonic()-tick,2),flush=True)
```
