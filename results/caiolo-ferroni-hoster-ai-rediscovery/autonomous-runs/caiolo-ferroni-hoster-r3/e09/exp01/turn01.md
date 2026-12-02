```python
import itertools
import math
import time
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache

import numpy as np

start = time.monotonic()
N = 1 << 15
ALL = N - 1
MAX_W = 10

# Bit v-1 denotes the nonzero vector with binary coordinates given by v.
@cache
def extend(S, v):
    b = 1 << (v - 1)
    if S & b:
        return S
    R, u = S | b, S
    while u:
        a = u & -u
        R |= 1 << ((a.bit_length() ^ v) - 1)
        u -= a
    return R

span = [0] * N
code = [0] * N
for m in range(1, N):
    b = m & -m
    span[m] = extend(span[m-b], b.bit_length())
    code[m] = code[m-b] + 3 ** (b.bit_length()-1)
rank = [s.bit_count().bit_length() for s in span]
spaces = sorted(set(span), key=lambda s: (rank[s], s))
subs = {s: [u for u in spaces if u & s == u] for s in spaces}
assert len(spaces) == 67

def image_tables():
    rows = []
    for a,b,c,d in itertools.permutations(range(1,16), 4):
        if c == a^b or d in (a^b,a^c,b^c,a^b^c):
            continue
        p = [0, a, b, a^b, c, a^c, b^c, a^b^c]
        rows.append(p[1:] + [u^d for u in p])
    assert len(rows) == 20160
    bits = (1 << (np.asarray(rows, dtype=np.int32).T - 1)).astype(np.uint16)
    def table(bits):
        t = np.zeros((1 << len(bits), 20160), dtype=np.uint16)
        for i in range(1, len(t)):
            b = i & -i
            t[i] = t[i-b] | bits[b.bit_length()-1]
        return t
    return table(bits[:8]), table(bits[8:])

lo, hi = image_tables()
def images(m):
    return lo[m & 255] | hi[m >> 8]

ids = np.full(3**15, -1, dtype=np.int16)
nc = np.asarray(code, dtype=np.int32)
seen = np.zeros(N, dtype=bool)
reps, sizes = [], []
for f in range(N):
    if seen[f]:
        continue
    fi = images(f)
    seen[fi] = True
    base = 2*nc[fi]
    stabf = fi == f
    comp = ALL ^ f
    t = comp
    while True:
        if ids[2*code[f]+code[t]] < 0:
            ti = images(t)
            i = len(reps)
            assert i < 32767
            ids[base + nc[ti]] = i
            reps.append((f,t))
            sizes.append(20160 // int(np.count_nonzero(stabf & (ti == t))))
        if not t:
            break
        t = (t-1) & comp

def idx(f,t):
    return int(ids[2*code[f]+code[t]])

dims = [rank[f|t] for f,t in reps]
spanning = [i for i,d in enumerate(dims) if d == 4]
assert ids.min() == 0 and sum(sizes) == 3**15
assert sum(sizes[i] for i in spanning) == 14317696
print("orbits by projection rank:", sorted(Counter(dims).items()),
      "spanning labeled:", sum(sizes[i] for i in spanning), flush=True)

# After a linear choice of section, restriction to a flat is another
# fiber matroid: its full set is f & Y, its thin set is t & L.
groups = []
for f,t in reps:
    g = defaultdict(Counter)
    for Y in subs[span[f|t]]:
        k = rank[Y]
        ff = f & Y
        for L in subs[Y]:
            tt = t & L
            if span[ff|tt] == Y:
                g[k,k-rank[L]][idx(ff,tt)] += 1
    groups.append([(k,h,tuple(counts.items())) for (k,h),counts in g.items()])
order = sorted(range(len(reps)), key=dims.__getitem__)

@cache
def gb(n,k):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return gb(n-1,k-1) + (1 << k)*gb(n-1,k)

def inj(h,b):
    if h > b:
        return 0
    return math.prod((1 << b)-(1 << a) for a in range(h))

# Packed exact polynomial evaluation. By Theorem 4.9 and the matroid
# R-labeling, H*(1) <= 2^r times the number of ambient complete flags,
# which is at most 2^(r(r+1)/2). Thus H* coefficients cannot carry.
R = MAX_W+4
bits = R*(R+1)//2 + R + 4
B = 1 << bits
geom = [(B**d-1)//(B-1) for d in range(R+2)]

def decode(v, degree):
    assert v >= 0
    a = [(v >> (bits*i)) & (B-1) for i in range(degree+1)]
    assert v >> (bits*(degree+1)) == 0 and a == a[::-1] and a[0] > 0
    return a

def gamma(a):
    n = len(a)-1
    g = []
    for j in range(n//2+1):
        g.append(a[j]-sum(c*math.comb(n-2*i,j-i) for i,c in enumerate(g)))
    assert all(c >= 0 for c in g)
    while len(g)>1 and g[-1] == 0:
        g.pop()
    return tuple(g)

def primitive(p):
    d = math.gcd(*p)
    return [v//d for v in p]

def variations(values):
    signs = [v > 0 for v in values if v]
    return sum(a != b for a,b in zip(signs,signs[1:]))

def sturm(g):
    a = primitive(list(g))
    b = primitive([i*g[i] for i in range(1,len(g))])
    chain = [a,b]
    while len(b)>1:
        u = a[:]
        while len(u)>=len(b):
            shift = len(u)-len(b)
            c = u[-1] if b[-1]>0 else -u[-1]
            u = [x*abs(b[-1]) for x in u]
            for j,y in enumerate(b):
                u[shift+j] -= c*y
            while u and u[-1] == 0:
                u.pop()
        if not u:
            break
        a,b = b,primitive([-x for x in u])
        chain.append(b)
    v = [variations([p[-1]*(-1)**(len(p)-1) for p in chain]),
         variations([p[0] for p in chain]),
         variations([p[-1] for p in chain])]
    return len(g)-len(chain[-1]), tuple(v)

def points(m):
    return [v for v in range(1,16) if m & (1 << (v-1))]

def mask(vs):
    return sum(1 << (v-1) for v in vs)

control = idx(mask([1,2,4,8]), mask([3,5,6,9,10,12,15]))

def sign_at_minus(g,q):
    a,b = q.numerator,q.denominator
    v,p = g[-1],1
    for c in reversed(g[:-1]):
        p *= b
        v = -a*v + c*p
    return (v>0)-(v<0)

def summarize(w,row):
    r = w+4
    hist = Counter()
    polys = {}
    for i in spanning:
        g = gamma(decode(row[i],r-1))
        if g not in polys:
            polys[g] = sturm(g)
        sf,v = polys[g]
        hist[len(g)-1,sf,v] += 1
        if v[0]-v[1] != sf:
            f,t = reps[i]
            print("CANDIDATE w,full,thin,H ascending,gamma,sf,variations:",
                  w,points(f),points(t),decode(row[i],r-1),g,sf,v,flush=True)
            return False
    # Independent reduced-kernel inversion on the all-full control:
    # on a projective interval of rank d the off-diagonal reduced
    # reversed sign-twisted characteristic kernel is prod(2^j x-1,1<=j<d).
    pg = [1]
    K = [None]+[math.prod((1<<j)*B-1 for j in range(1,d)) for d in range(1,r+1)]
    for n in range(1,r+1):
        pg.append(sum(gb(n,j)*pg[j]*K[n-j] for j in range(n)))
    assert pg[r] == row[idx(ALL,0)]
    print("w",w,"distinct H",len(polys),
          "(deg gamma, sqfree deg, Sturm at -inf,0,+inf):",dict(hist),
          "elapsed",round(time.monotonic()-start,1),flush=True)
    if w == 5:
        print("mixed control H ascending:",decode(row[control],r-1),
              "gamma:",gamma(decode(row[control],r-1)),flush=True)
        grid = sorted({Fraction(j)*Fraction(2)**k for j in (1,3,5,7) for k in range(-10,11)})
        cuts = []
        for q in grid:
            if all(sign_at_minus(g,q) == (-1)**(len(cuts)+1) for g in polys):
                cuts.append(q)
                if len(cuts) == (r-1)//2-1:
                    break
        print("common interior alternating cuts from zero toward -infinity:",
              [str(-q) for q in cuts],flush=True)
    return True

past, early = [], []
stop = False
for s in range(MAX_W+1):
    weights = [[gb(s,j)*inj(h,s-j) for h in range(5)] for j in range(s)]
    F = [0]*len(reps)
    H = [0]*len(reps)
    for i in order:
        n = dims[i]
        r = n+s
        if not r:
            F[i] = H[i] = 1
            continue
        sub = [0]*(r+1)
        for j in range(s):
            wj = weights[j]
            for k,h,val in past[j][i]:
                if wj[h]:
                    sub[r-j-k] += wj[h]*val
        for k,h,pairs in groups[i]:
            if h == 0 and k < n:
                sub[n-k] += sum(c*F[u] for u,c in pairs)
        # F=A^{-1} from FA=1, H=FT.  The diagonal T term
        # cancels the last power of x in each proper-flat summand.
        F[i] = sum((v if d%2 else -v)*geom[d+1] for d,v in enumerate(sub) if v)
        H[i] = sum((v if d%2 else -v)*geom[d] for d,v in enumerate(sub) if v)
    if s < 5:
        early.append(H)
    else:
        if not summarize(s,H):
            break
        if s == 5:
            for j in (4,3,2,1,0):
                if not summarize(j,early[j]):
                    stop = True
                    break
            early.clear()
            if stop:
                break
    if s < MAX_W:
        past.append([[(k,h,sum(c*F[u] for u,c in pairs)) for k,h,pairs in grp]
                     for grp in groups])
```
