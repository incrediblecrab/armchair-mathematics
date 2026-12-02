```python
from collections import Counter, defaultdict
from functools import cache, lru_cache
from itertools import combinations, combinations_with_replacement, permutations
from fractions import Fraction
from math import comb
from time import monotonic
import sympy as sp

start = monotonic()
def tensor(a,b):
    return (b if a&1 else 0) ^ (b<<2 if a&2 else 0)

pairs = [(a,b) for a in (1,2,3) for b in (1,2,3)]
planes = [({tensor(a,j) for j in range(4)}, {tensor(j,b) for j in range(4)})
          for a,b in pairs]
sums = [{v^w for v in A for w in B} for A,B in planes]

@cache
def points(s):
    return tuple(i for i in range(32) if s>>i&1)

@cache
def norm(s):
    pts = points(s)
    return min(sum(1<<(p^a) for p in pts) for a in pts)

shapes = tuple(norm(sum(1<<p for p in A) + sum(1<<(16^shift^p) for p in B))
               for (A,B),S in zip(planes,sums)
               for shift in (0,next(i for i in range(16) if i not in S)))
assert len(set(shapes)) == 18

group = set()
for p in permutations((1,2,3)):
    for q in permutations((1,2,3)):
        for tr in (0,1):
            dest = []
            for a,b in pairs:
                c,d = p[a-1],q[b-1]
                dest.append(pairs.index((d,c) if tr else (c,d)))
            for shift in range(16):
                group.add(tuple(2*y+(e^(shift not in sums[y])) for y in dest for e in range(2)))
group = tuple(group)

canon = {}
def orbits(m):
    seen = set()
    out = []
    for a in combinations_with_replacement(range(18),m):
        if a in seen:
            continue
        orb = {tuple(sorted(g[x] for x in a)) for g in group}
        assert seen.isdisjoint(orb)
        seen.update(orb)
        if m < 6:
            canon.update(dict.fromkeys(orb,a))
        out.append((a,len(orb)))
    assert len(seen) == comb(17+m,m)
    return out

cases = [orbits(m) for m in range(7)]
print("group size",len(group),"orbit counts by m",[len(c) for c in cases],
      "seconds",round(monotonic()-start,1),flush=True)

# The ambient space is W plus independent path bits q_i. In W the core has
# dimension k%5; k>=5 also includes the common quotient bit z (encoded 16).
def dim(k):
    return k%5 + (k>=5)

@cache
def restrictions(k):
    vs = tuple(range(1<<(k%5)))
    ambient = vs if k<5 else vs+tuple(16^v for v in vs)
    spaces = {frozenset((0,))}
    for v in vs[1:]:
        spaces.update([U|frozenset(u^v for u in U) for U in spaces if v not in U])
    data = []
    for U in sorted(spaces,key=lambda u:(len(u),sorted(u))):
        coord = {0:0}
        for v in sorted(U):
            if v not in coord:
                bit = len(coord)
                coord.update({v^w:bit^c for w,c in coord.items()})
        d = len(U).bit_length()-1
        lifts = [(d,coord)]
        if k>=5:
            for t in vs:
                if min(t^u for u in U)==t:
                    lifts.append((5+d,dict(coord)|{16^t^u:16^c for u,c in coord.items()}))
        for j,cc in lifts:
            if j != k:
                data.append((j,cc,{v:min(v^u for u in cc) for v in ambient}))
    return data

@cache
def cuts(k,s):
    out = []
    for _,cc,cos in restrictions(k):
        buckets = defaultdict(list)
        for v in points(s):
            buckets[cos[v]].append(v)
        types = Counter(norm(sum(1<<cc[v^l[0]] for v in l)) for l in buckets.values())
        out.append(tuple(sorted(types.items())))
    return tuple(out)

BITS = 96
X = 1<<BITS

@lru_cache(maxsize=100000)
def collect(k,chosen,opts):
    if not opts:
        f = val(k,chosen)[0]
        return f,f
    tail = opts[:-1]
    a,b = collect(k,chosen,tail)
    b <<= BITS
    for s,c in opts[-1]:
        p,q = collect(k,tuple(sorted(chosen+(s,))),tail)
        a += c*p
        b += c*q
    return a,b

def val(k,ps):
    return value(k,canon.get(ps,ps) if k==9 else ps)

@lru_cache(maxsize=220000)
def value(k,ps):
    masks = tuple(shapes[i] for i in ps) if k==9 else ps
    if k>=5 and not any(s>>16 for s in masks):
        return 0,0
    r = dim(k)+len(ps)
    if r==0:
        return 1,1
    # f=(-1)^rank F*(bottom,flat)(X); p and w are the sums of f and X^gap*f.
    p = w = 0
    for l in range(len(ps)):
        a = sum(c*val(k,sub)[0] for sub,c in Counter(combinations(ps,l)).items())
        p += a
        w += a<<(BITS*(len(ps)-l))
    pats = Counter((j,tuple(sorted(opts))) for (j,_,_),*opts
                   in zip(restrictions(k),*(cuts(k,s) for s in masks)))
    for (j,opts),mult in pats.items():
        a,b = collect(j,(),opts)
        p += mult*a
        w += (mult*b)<<(BITS*(dim(k)-dim(j)))
    f,rem = divmod(p-X*w,X-1)
    assert rem==0
    return f, (-1)**r*(w+f)

z = sp.Symbol("t")
def variations(signs):
    signs = [s>0 for s in signs if s!=0]
    return sum(int(a!=b) for a,b in zip(signs,signs[1:]))

def test(a):
    r = len(a)+5
    assert (15+8*len(a))**r * 2**r < X
    packed = val(9,a)[1]
    h = []
    for _ in range(r):
        packed,c = divmod(packed,X)
        h.append(c)
    assert packed==0 and h==h[::-1] and h[0]>0
    g = []
    for i in range((r-1)//2+1):
        g.append(h[i]-sum(c*comb(r-1-2*j,i-j) for j,c in enumerate(g)))
    assert all(c>=0 for c in g)
    P = sp.Poly.from_list(g[::-1],z,domain=sp.QQ)
    Q = P.sqf_part()
    st = Q.sturm()
    v = variations([p.LC()*(-1)**p.degree() for p in st])
    u = variations([p.TC() for p in st])
    return tuple(g),(int(Q.degree()),v,u)

def summarize(rows):
    gs = sorted({row[2] for row in rows})
    d = len(gs[0])-1
    print("tested",len(rows),"covered",sum(row[1] for row in rows),
          "distinct gamma",len(gs),"Sturm histogram",dict(Counter(row[3] for row in rows)))
    ratio,a,i = min((Fraction(g[i]**2,g[i-1]*g[i+1]),a,i)
                    for a,_,g,_ in rows for i in range(1,d) if g[i-1]*g[i+1])
    print("minimum adjacent ratio",ratio,"at",a,"index",i)
    xs = sorted({Fraction(n,2**b) for b in range(15) for n in (1,3,5,7)})
    cuts_so_far = []
    lo = Fraction(0)
    for j in range(1,d):
        for x in xs:
            if x<=lo:
                continue
            n,b = x.numerator,x.denominator
            weights = [(-1)**j*(-n)**i*b**(d-i) for i in range(d+1)]
            margin = min(sum(c*w for c,w in zip(g,weights)) for g in gs)
            if margin>0:
                cuts_so_far.append((str(-x),margin))
                lo = x
                break
        else:
            break
    print("common cuts and minimum signed cleared values",cuts_so_far,flush=True)

for m in (4,6):
    rows = []
    for i,(a,mult) in enumerate(cases[m]):
        g,st = test(a)
        rows.append((a,mult,g,st))
        bad = st[1]-st[2]!=st[0]
        if i<2 or i%40==0 or bad:
            print("m",m,"case",i,a,"orbit",mult,"gamma",g,"Sturm",st,
                  "seconds",round(monotonic()-start,1),flush=True)
        if bad or monotonic()-start>258:
            break
    print("rank",m+5,"total orbits",len(cases[m]),"completed",len(rows))
    summarize(rows)
    if bad or len(rows)<len(cases[m]):
        break
```
