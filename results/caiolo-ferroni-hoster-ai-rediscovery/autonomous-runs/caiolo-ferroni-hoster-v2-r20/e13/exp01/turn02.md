```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import comb, factorial, frexp
import numpy as np
import sympy as sp

# Complete the asymmetric box: all 4^6 ordered multiplicity vectors, both deltas.
x = sp.Symbol("x")
NMAX, SHIFT = 33, 224
B = 1 << SHIFT
assert 2**NMAX * factorial(NMAX) < B
C = [[comb(i, j) for j in range(NMAX + 1)] for i in range(NMAX + 1)]

spaces = {frozenset({0})}
for v in range(1, 16):
    spaces |= {s | frozenset(v ^ u for u in s) for s in spaces}
V = sorted(sum(1 << (u-1) for u in s if u) for s in spaces)
dim = [(v.bit_count()+1).bit_length()-1 for v in V]
pts = [[i for i in range(15) if v >> i & 1] for v in V]
below = [[i for i,w in enumerate(V) if w & v == w] for v in V]
rel = []
for v in range(len(V)):
    row = []
    for w in below[v][:-1]:
        mids = []
        for u in below[v]:
            if V[w] & V[u] == V[w]:
                d = dim[v]-dim[u]
                mids.append((u, (-1)**d * 2**comb(d,2)))
        row.append((w, mids))
    rel.append(row)
assert len(V) == 67

data = [(0, (1,))]
@lru_cache(None)
def aggregate(dv, n, sig):
    # Sum L H*=Z over all k-sets spanning this subspace.
    # A noncyclic set has h=0; deleting its coloops leaves the same equation.
    hist0 = dict(sig)[0]
    rhs = [0]*(n+1)
    for k in range(dv, n+1):
        cnt = sum(c*C[m][k] for m,c in hist0)
        rhs[k] = ((-1)**(k-dv)*cnt*(B-1)) << (SHIFT*(k-dv))
    for src, hist in sig:
        dw, vals = data[src]
        for j,h in enumerate(vals):
            if not h:
                continue
            for k in range(j+dv-dw, n+1):
                ext = sum(c*C[m-j][k-j] for m,c in hist if m >= k)
                if ext:
                    d = k-j-dv+dw
                    t = ext*((h << (SHIFT*(d+1)))-h)
                    rhs[k] += t if d % 2 else -t
    ans = [0]*(n+1)
    for j in range(dv, n+1):
        h, rem = divmod(rhs[j], B-1)
        assert not rem and h >= 0
        ans[j] = h
        if h:
            for k in range(j+1, n+1):
                d = k-j
                t = C[n-j][d]*((h << (SHIFT*(d+1)))-h)
                rhs[k] += t if d % 2 else -t
    data.append((dv, tuple(ans)))
    return len(data)-1

def canon(t, delta):
    a, b = t[:3], t[3:]
    if delta == 0:
        # GL(2,2) on each complementary line, and exchange the two lines.
        p,q = sorted((tuple(sorted(a)),tuple(sorted(b))))
        return p+q
    # The three outside vectors sum to e1. Any permutation extends to
    # a linear map fixing L pointwise; e2 and e1+e2 are interchangeable.
    return (a[0],)+tuple(sorted(a[1:]))+tuple(sorted(b))

@lru_cache(None)
def H(t, delta):
    mult = [1]*15
    for v,m in zip((1,2,3,4,8,12^delta),t):
        mult[v-1] = m
    ns = [sum(mult[i] for i in p) for p in pts]
    ids = [0]
    for v in range(1,len(V)):
        agg = defaultdict(Counter)
        for w,mids in rel[v]:
            h = agg[ids[w]]
            for u,mu in mids:
                h[ns[u]] += mu
        sig = tuple(sorted((i,tuple(sorted((m,c) for m,c in h.items() if c)))
                           for i,h in agg.items()))
        ids.append(aggregate(dim[v],ns[v],sig))
    n = ns[-1]
    h = data[ids[-1]][1][n]
    co = tuple((h >> (SHIFT*i)) & (B-1) for i in range(n-4))
    assert h >> (SHIFT*(n-4)) == 0 and co == co[::-1] and co[0] > 0
    return co

def variation(s):
    s = [int(a) for a in s if a]
    return sum(a != b for a,b in zip(s,s[1:]))

def sturm(f):
    seq = [f, f.diff()]
    while seq[-1].degree() > 0:
        q = seq[-1]
        r = -seq[-2].prem(q if q.LC() > 0 else -q)
        assert not r.is_zero
        seq.append(r.primitive()[1])
    v = [sp.sign(p.LC()) for p in seq]
    return (variation([s*(-1)**p.degree() for s,p in zip(v,seq)]),
            variation([sp.sign(p.TC()) for p in seq]), variation(v))

def gamma_brackets(g):
    # Floating points propose dyadic brackets only. Exact sign changes in
    # disjoint intervals accounting for the full degree certify all of them.
    def value(k,q):
        h,scale = g[-1],1
        for c in g[-2::-1]:
            scale *= q
            h = c*scale-k*h
        return h
    iv = []
    for r in np.roots(np.asarray(g[::-1],dtype=float)):
        u = float(-r.real)
        if u <= 0 or r.imag != 0:
            break
        q = 1 << max(0, 44-frexp(u)[1])
        k = int(u*q)
        for b in (1,4,16,64,256,1024,4096,16384):
            lo,hi = k-b,k+1+b
            if lo > 0 and value(lo,q)*value(hi,q) < 0:
                iv.append((Fraction(lo,q), Fraction(hi,q)))
                break
    iv.sort()
    if len(iv) == len(g)-1 and all(a[1]<b[0] for a,b in zip(iv,iv[1:])):
        return tuple(iv)
    p = sp.Poly.from_list(g[::-1],x,domain=sp.ZZ)
    iv = []
    for (lo,hi),e in reversed(p.intervals(eps=sp.Rational(1,10**24))):
        assert e == 1 and hi < 0
        iv.append((Fraction(-int(hi.p),int(hi.q)),Fraction(-int(lo.p),int(lo.q))))
    assert len(iv) == len(g)-1
    return tuple(iv)

@lru_cache(None)
def certificate(co):
    f = sp.Poly.from_list(co[::-1],x,domain=sp.ZZ)
    sq = tuple((p.degree(),e,sturm(p)) for p,e in f.sqf_list()[1])
    if not all(v[0]-v[1] == d for d,e,v in sq):
        return sq,None,None
    d = f.degree()
    g = []
    for j in range(d//2+1):
        g.append(co[j]-sum(a*comb(d-2*i,j-i) for i,a in enumerate(g)))
    assert g[-1] > 0
    return sq,tuple(g),gamma_brackets(g)

box = list(product(range(1,5),repeat=6))
keys = [{canon(t,delta) for t in box} for delta in (0,1)]
assert [len(k) for k in keys] == [210,800]
for delta in (0,1):
    for t in sorted(keys[delta]):
        co = H(t,delta)
        sq,g,iv = certificate(co)
        if iv is None:
            print("COUNTEREXAMPLE",t,delta,"ascending H",co,"sqf/Sturm",sq,flush=True)
            raise SystemExit
    print("finished delta",delta,"symmetry representatives",len(keys[delta]),flush=True)

bydegree = defaultdict(set)
examples = defaultdict(list)
unequal = repeats = 0
for t in box:
    f0,f1 = (H(canon(t,i),i) for i in (0,1))
    # Independent constant-term prediction: expand T_N(0,1) by marked
    # independent subsets. The outside triple has eight basis extensions
    # only in the twisted case; of the three marked line points two extend it.
    assert f1[0]-f0[0] == (5+t[1]+t[2])*(t[3]-1)*(t[4]-1)*(t[5]-1)
    unequal += f0 != f1
    for i,f in enumerate((f0,f1)):
        d = len(f)-1
        sq,g,iv = certificate(f)
        repeats += any(e>1 for _,e,_ in sq)
        bydegree[d].add(f)
        examples[f].append((t,i))

def enclose(lo,hi):
    q = 10**9
    return (lo.numerator*q//lo.denominator,
            -((-hi.numerator*q)//hi.denominator),q)

print("ordered pairs",len(box),"unequal",unequal,"distinct H",len(examples),
      "cases with repeated roots",repeats,flush=True)
gaps = {}
for f in examples:
    sq,g,iv = certificate(f)
    gaps[f] = (min(b[0]/a[1] for a,b in zip(iv,iv[1:])),
               min(b[1]/a[0] for a,b in zip(iv,iv[1:])))
ul = min(v[1] for v in gaps.values())
print("global minimum adjacent gamma-root modulus ratio",enclose(min(v[0] for v in gaps.values()),ul))
for f,(lo,hi) in gaps.items():
    if lo <= ul:
        print("minimum contender",examples[f][:8],"number of occurrences",len(examples[f]),
              "ratio",enclose(lo,hi),"sqf/Sturm",certificate(f)[0])
# Check if a single separator system certifies an entire degree at once.
common = {}
for d,fs in sorted(bydegree.items()):
    ivs = [certificate(f)[2] for f in fs]
    bands = [(min(iv[i][0] for iv in ivs),max(iv[i][1] for iv in ivs))
             for i in range(d//2)]
    common[d] = all(a[1] < b[0] for a,b in zip(bands,bands[1:]))
    if common[d]:
        sep = [Fraction(0)]
        for a,b in zip(bands,bands[1:]):
            q = 1
            while (a[1]*q).__floor__()+1 >= b[0]*q:
                q *= 2
            sep.append(Fraction((a[1]*q).__floor__()+1,q))
        if d in (10,28):
            print("degree",d,"common gamma separators (positive moduli, then infinity)",
                  [str(s) for s in sep])
print("distinct H by degree",[(d,len(fs)) for d,fs in sorted(bydegree.items())])
print("degrees with common strict gamma separation",[d for d in common if common[d]],flush=True)
```
