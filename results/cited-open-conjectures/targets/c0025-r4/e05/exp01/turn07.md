```python
from collections import Counter
from fractions import Fraction
from itertools import permutations, product, combinations
from math import gcd, lcm, prod
import numpy as np
from sympy.combinatorics import Permutation, PermutationGroup

bound = Fraction(89, 325)

def report(name, N, cols, rows):
    # cols contains (class identifier, cyclic order, normalizer order).
    w = {}
    for c, d, normal in cols:
        diag, r = divmod(normal, d)
        assert not r and N % normal == 0
        phi = sum(gcd(k, d) == 1 for k in range(d))
        w[c], r = divmod(N * phi, d * diag)
        assert not r
    assert sum(w.values()) == N
    print(name, "unrestricted mass", sum(w.values()), "cyclic classes", len(cols),
          "maximal classes", len(rows), flush=True)
    results = []
    for H, index, m in rows:
        assert m.keys() == w.keys() and all(v >= 0 for v in m.values())
        assert sum(m[c]*w[c] for c in w) == N
        omitted = tuple((c, d, w[c]) for c,d,_ in cols if not m[c])
        D = sum(t[-1] for t in omitted)
        results.append((Fraction(D, N), index, H, D, omitted))
    for delta, index, H, D, omitted in sorted(results):
        print(H, "index", index, "D", D, "delta", delta, "margin", 325*D-89*N)
        if delta == min(r[0] for r in results) or delta <= bound:
            print("  omitted (class,order,generator mass):", omitted)
    print("minimum gap", min(r[0] for r in results)-bound, flush=True)

def order(p):
    seen = set()
    d = 1
    for i in range(len(p)):
        if i not in seen:
            k = 0
            while i not in seen:
                seen.add(i)
                i = int(p[i])
                k += 1
            d = lcm(d, k)
    return d

# J1: use its seven ATLAS maximal classes. The Sylow 3 and 5
# normalizers are D6 x D10: each Sylow subgroup is characteristic
# there, and that direct product is maximal. The Sylow 7,11,19
# normalizers are 7:6, 11:10, 19:6. The elementary abelian Sylow 2
# has a transitive 7 on its nonidentity elements, and C_G(2)=2 x A5.
# A cyclic 6 or 10 has a unique involution, reducing its conjugacy
# and normalizer to that centralizer. A cyclic 15 lies only in the
# maximal type D6 x D10, where it is characteristic.
N = 175560
normalizers = {1:N, 2:120, 3:60, 5:60, 6:12, 7:42, 10:20, 11:110,
               15:60, 19:114}
jcols = [(d, d, norm) for d,norm in sorted(normalizers.items())]
mass = {d:(N//norm)*sum(gcd(i,d)==1 for i in range(d))
        for d,norm in normalizers.items()}
assert sum(mass.values()) == N

def affine(p, complement):
    units = [a for a in range(1,p) if pow(a,complement,p)==1]
    assert len(units) == complement
    return Counter(order([(a*i+b)%p for i in range(p)]) for a in units for b in range(p))

def direct(A, B):
    R = Counter()
    for a,x in A.items():
        for b,y in B.items():
            R[lcm(a,b)] += x*y
    return R

q = 11
L = set()
for a,b,c,d in product(range(q),repeat=4):
    if (a*d-b*c)%q != 1:
        continue
    def mob(x):
        u,v = (a,c) if x==q else ((a*x+b)%q,(c*x+d)%q)
        return (u*pow(v,-1,q))%q if v else q
    L.add(bytes(map(mob,range(q+1))))
assert len(L) == 660

def m8(a,b):
    v = 0
    while b:
        if b&1: v ^= a
        a = (a<<1) ^ (11 if a&4 else 0)
        b >>= 1
    return v

Frob = [list(range(8))]
for _ in range(2):
    Frob.append([m8(x,x) for x in Frob[-1]])
gamma = {bytes(m8(a,x)^b for x in f) for f in Frob for a in range(1,8) for b in range(8)}
assert len(gamma) == 168
a5 = Counter(order(p) for p in permutations(range(5))
             if sum(u>v for i,u in enumerate(p) for v in p[i+1:])%2==0)
jrows = []
for H,spec in [
        ("PSL2(11)",Counter(map(order,L))), ("2^3:7:3",Counter(map(order,gamma))),
        ("2 x A5",direct({1:1,2:1},a5)), ("19:6",affine(19,6)),
        ("11:10",affine(11,10)), ("D6 x D10",direct(affine(3,2),affine(5,2))),
        ("7:6",affine(7,6))]:
    h = sum(spec.values())
    assert N%h == 0 and spec.keys() <= mass.keys()
    marks = {}
    for d,w in mass.items():
        marks[d], r = divmod((N//h)*spec[d], w)
        assert not r
    jrows.append((H,N//h,marks))
report("J1",N,jcols,jrows)

# M22 is the pointwise stabilizer of coordinates 22 and 23 in M24.
n, full = 24, (1<<24)-1
code = [0]
for j in range(12):
    v = sum(1<<(i+j) for i in (0,1,5,6,7,9,11))
    v |= (v.bit_count() & 1)<<23
    code += [w^v for w in code]
octads = {w for w in code if w.bit_count()==8}
dodecads = {w for w in code if w.bit_count()==12}

def mapmask(p,w):
    z = 0
    while w:
        b = w & -w
        z |= 1<<int(p[b.bit_length()-1])
        w ^= b
    return z

O = min(octads)
outside = [i for i in range(n) if not (O>>i)&1]
def sig(x):
    return {tuple(sorted(w&O for w in octads if (w>>x)&(w>>y)&1
                         and (w&O).bit_count()==4)): y for y in outside if y!=x}
x,y = outside[:2]
sx,sy = sig(x),sig(y)
assert sx.keys()==sy.keys() and len(sx)==15
extra = list(range(n))
extra[x] = y
for key,u in sx.items():
    extra[u] = sy[key]
gs = [[(i+1)%23 for i in range(23)]+[23],
      [23]+[(-pow(i,-1,23))%23 for i in range(1,23)]+[0], extra]
assert all({mapmask(p,w) for w in octads}==octads for p in gs)
M = PermutationGroup([Permutation(p) for p in gs])
base, sg = M.schreier_sims_incremental(base=[23,22])
assert list(base[:2]) == [23,22] and M.order()==244823040
I = np.arange(n,dtype=np.uint8)
ss = [np.array(s.array_form,dtype=np.uint8) for s in sg if s(23)==23 and s(22)==22]
Hgens = [s.tolist() for s in ss]
P = I.reshape(1,n)
for b in base[2:]:
    orb, visited = [I], {b}
    for t in orb:
        for s in ss:
            a = int(s[t[b]])
            if a not in visited:
                visited.add(a)
                orb.append(s[t])
    P = P[:,np.stack(orb)].reshape(-1,n)
    ss = [s for s in ss if s[b]==b]
N = len(P)
assert N==443520
bs = list(base[2:])
assert n**len(bs)<2**63
f = n**np.arange(len(bs),dtype=np.int64)
keys = P[:,bs] @ f
sort = np.argsort(keys)
sk = keys[sort]
assert np.all(sk[1:] != sk[:-1])
def lookup(img):
    k = img @ f
    j = np.searchsorted(sk,k)
    assert np.array_equal(sk[j],k)
    return sort[j]
Pinv = np.argsort(P,axis=1).astype(np.uint8)
allg = np.arange(N)[:,None]
images = P[:,bs]
labels = np.full(N,-1,dtype=np.int32)
reps, mcols = [], []
while np.any(labels<0):
    a = int(np.flatnonzero(labels<0)[0])
    g = P[a]
    c, d = len(reps), order(g)
    powers = [I]
    for _ in range(1,d):
        powers.append(g[powers[-1]])
    generators = lookup(np.stack([v for k,v in enumerate(powers) if gcd(k,d)==1])[:,bs])
    conj = lookup(Pinv[allg,g[images]])
    normal = int(np.count_nonzero(np.isin(conj,generators)))
    # Label generators of all conjugates, distinguishing classes even if
    # their permutations on 24 coordinates have the same cycle shape.
    for u in generators:
        if labels[u] == c:
            continue
        cu = np.unique(lookup(Pinv[allg,P[u][images]]))
        assert np.all(labels[cu]==-1)
        labels[cu] = c
    assert np.count_nonzero(labels==c) == (N//normal)*len(generators)
    reps.append(g)
    mcols.append((c,d,normal))

special = (1<<22)|(1<<23)
pairs12 = {tuple(sorted((w,full^w))) for w in dodecads}
def single(ws):
    return {(w,) for w in ws}
geoms = [
    ("point", single(1<<i for i in range(22))),
    ("duad", single((1<<i)|(1<<j) for i,j in combinations(range(22),2))),
    ("hexad", single(w for w in octads if w&special==special)),
    ("heptad + coordinate 22", single(w for w in octads if w&special==1<<22)),
    ("heptad + coordinate 23", single(w for w in octads if w&special==1<<23)),
    ("octad", single(w for w in octads if not w&special)),
    ("dodecad pair, coordinates together", {t for t in pairs12 if t[0]&special in (0,special)}),
    ("dodecad pair, coordinates apart", {t for t in pairs12 if (t[0]&special).bit_count()==1})]
assert sorted(len(S) for _,S in geoms)==[22,77,176,176,231,330,616,672]
mrows = []
for H,S in geoms:
    def objmap(p):
        f = {w:mapmask(p,w) for t in S for w in t}
        return lambda t:tuple(sorted(f[w] for w in t))
    maps = [objmap(p) for p in Hgens]
    t = next(iter(S))
    orbit, seen = [t],{t}
    for t in orbit:
        for act in maps:
            u = act(t)
            if u not in seen:
                assert u in S
                seen.add(u)
                orbit.append(u)
    assert seen==S
    marks = {}
    for c,g in enumerate(reps):
        act = objmap(g)
        marks[c] = sum(act(t)==t for t in S)
    mrows.append((H,len(S),marks))
report("M22",N,mcols,mrows)
```
