```python
from itertools import combinations, permutations
from functools import lru_cache
from math import comb, factorial, gcd
from fractions import Fraction
from collections import defaultdict, Counter

N = 20
edges = list(combinations(range(4), 2))  # 12,13,14,23,24,34
perms = [
    tuple(edges.index(tuple(sorted((p[i], p[j])))) for i, j in edges)
    for p in permutations(range(4))
]
shift = tuple(7*i for i in range(6))
unit = tuple(1 << s for s in shift)

def key(y):
    return sum(a << s for a, s in zip(y, shift))

def rank(y):
    # Bipartite matching by minimum vertex cover. For chosen right vertices
    # T, every column whose support is not contained in T must be covered.
    a,b,c,d,e,f = y
    n = sum(y)
    return min(n, 2+n-max(y), 3+min(a+b+c, a+d+e, b+d+f, c+e+f), 4)

def compositions(n, k):
    if k == 1:
        yield (n,)
    else:
        for i in range(n+1):
            for tail in compositions(n-i, k-1):
                yield (i,) + tail

@lru_cache(None)
def box3(a,b,c):
    return tuple(
        (i + (j << 7) + (k << 14), comb(a,i)*comb(b,j)*comb(c,k))
        for i in range(a+1) for j in range(b+1) for k in range(c+1)
    )

# Pack H(x) as H(B). Theorem 4.9 and the maximal-chain labeling give
# H(1) <= 2^N N!: a sequence of labels determines its chain by closure.
W = N + factorial(N).bit_length() + 2
B = 1 << W
R = [(-B)**i for i in range(N+1)]
Q = [(-1)**i * ((B**(i+1)-1)//(B-1)) for i in range(N+1)]
allvals, cyclic = {}, {}

@lru_cache(None)
def gamma(d, h):
    if not d:
        assert h == 1
        return (1,)
    c = [(h >> (W*i)) & (B-1) for i in range(d)]
    assert h >> (W*d) == 0 and c == c[::-1]
    g = []
    for i in range((d-1)//2+1):
        a = c[i]
        g.append(a)
        for j in range(d-2*i):
            c[i+j] -= a*comb(d-1-2*i,j)
    assert not any(c) and g[0] > 0 and min(g) >= 0
    while g[-1] == 0:
        g.pop()
    return tuple(g)

def primitive(a):
    a = list(a)
    while a and not a[-1]:
        a.pop()
    if not a:
        return ()
    g = gcd(*a)
    return tuple(t//g for t in a)

def sign(a):
    return (a > 0) - (a < 0)

def variations(s):
    s = [i for i in s if i]
    return sum(a != b for a,b in zip(s,s[1:]))

@lru_cache(None)
def sturm(g):
    a = primitive(g)
    b = primitive(i*g[i] for i in range(1,len(g)))
    chain = [a]
    while b:
        chain.append(b)
        r = a
        while len(r) >= len(b):
            k = len(r)-len(b)
            t = gcd(r[-1], b[-1])
            u = abs(b[-1])//t
            v = sign(b[-1])*(r[-1]//t)
            s = [u*c for c in r]
            for i,c in enumerate(b):
                s[k+i] -= v*c
            r = primitive(s)
        a,b = b, tuple(-c for c in r)
    vm = variations(sign(p[-1])*(-1)**(len(p)-1) for p in chain)
    vz = variations(sign(p[0]) for p in chain)
    vp = variations(sign(p[-1]) for p in chain)
    return len(g)-len(chain[-1]), vm, vz, vp

def register(y):
    k = key(y)
    if k in allvals:
        return None
    n = sum(y)
    r = rank(y)
    d = n-r
    coloop = None
    for i, v in enumerate(y):
        if v and rank(y[:i]+(v-1,)+y[i+1:]) < r:
            coloop = i
            break
    if coloop is not None:
        # A coloop of N is a loop of M; removing it preserves the flat lattice.
        dd, h = allvals[k-unit[coloop]]
        assert dd == d
    elif n == 0:
        h = 1
    else:
        # For a fixed complementary set Y, upper flats correspond to cyclic
        # Z subset Y. Each suboccupancy z has multiplicity prod_i C(y_i,z_i).
        # The rank gap is nullity(Y)-nullity(Z). Solve (Q H*)_{X,E}=R_{X,E}.
        acc = [0]*d
        lows = box3(*y[:3])
        for hi, wh in box3(*y[3:]):
            base = hi << 21
            for lo, wl in lows:
                item = cyclic.get(base+lo)
                if item is not None:
                    dz, hz = item
                    acc[dz] += (wh*wl)*hz
        h = R[d] - sum(Q[d-j]*v for j,v in enumerate(acc))
    orbit = {sum(y[i] << s for i,s in zip(p,shift)) for p in perms}
    value = d,h
    for u in orbit:
        allvals[u] = value
        if coloop is None:
            cyclic[u] = value
    return r, value, len(orbit)

# Seed downsets first, so that the seed output is independent of the later sweep.
seeds = {(i,j):(10,i,j,3-i,3-j,0) for i in range(4) for j in range(4)}
from itertools import product
down = {z for y in seeds.values() for z in product(*(range(v+1) for v in y))}
for y in sorted(down, key=lambda a:(sum(a),a)):
    register(y)
seedgroups = defaultdict(list)
for split,y in seeds.items():
    seedgroups[gamma(*allvals[key(y)])].append(split)
print("SEEDS: split=(m13,m14); ascending gamma; (sqfree degree,V(-inf),V(0),V(+inf))")
for g,splits in seedgroups.items():
    print(splits, g, sturm(g))

def eval_neg(g,t):
    a,b = t.numerator,t.denominator
    return sum(c*(-a)**i*b**(len(g)-1-i) for i,c in enumerate(g))

grid = sorted({Fraction(j,16)*Fraction(2)**k for j in range(16,32)
               for k in range(-24,9)} | {Fraction(1,j) for j in range(1,257)})
deg = len(next(iter(seedgroups)))-1
wanted, cuts, i = -1, [], 0
while len(cuts) < deg-1 and i < len(grid):
    band = []
    while i < len(grid) and all(sign(eval_neg(g,grid[i])) == wanted for g in seedgroups):
        band.append(grid[i])
        i += 1
    if band:
        cuts.append(min(band,key=lambda t:t.numerator+t.denominator))
        wanted = -wanted
    else:
        i += 1
if len(cuts) == deg-1:
    print("Seed common cuts from 0 toward -infinity:", [str(-t) for t in cuts])
    print("Minimum signed homogenized evaluations:",
          [min((-1)**j*eval_neg(g,t) for g in seedgroups) for j,t in enumerate(cuts,1)])
print(flush=True)

# Exhaust all coordinate-pair multiplicities, not just selected perturbations.
# Redo the orbit census from scratch so seed downsets are not double counted.
allvals.clear()
cyclic.clear()
print("n | labeled rank-four profiles | S4 orbits | different gammas | "
      "(gamma degree,sqfree degree,negative roots):orbit count", flush=True)
for n in range(N+1):
    labeled = 0
    polys = set()
    hist = Counter()
    for y in compositions(n,6):
        result = register(y)
        if result is None:
            continue
        r,value,orbit_size = result
        if r != 4:
            continue
        g = gamma(*value)
        sq,vm,vz,vp = sturm(g)
        if vm-vz != sq:
            print("CANDIDATE", y, "gamma", g, "Sturm", (sq,vm,vz,vp), flush=True)
            raise SystemExit
        hist[len(g)-1,sq,vm-vz] += 1
        polys.add(g)
        labeled += orbit_size
    if hist:
        print(n,labeled,sum(hist.values()),len(polys),dict(hist),flush=True)
```
