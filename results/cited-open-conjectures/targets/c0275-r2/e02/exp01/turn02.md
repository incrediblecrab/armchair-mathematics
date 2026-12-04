```python
from itertools import combinations, permutations
from collections import Counter
from math import comb, prod
import numpy as np

# Rebuild from the printed seed alone, without the saved face data.
seed = "0++++++++++++------0--+0----++++++--0---+--++0-----+0--++0+++---0------+++---+++++++"
I = range(9)
triples = list(combinations(I, 3))
assert len(seed) == len(triples)
ch = {}
for t, c in zip(triples, seed):
    for w in permutations(t):
        inv = sum(x > y for x, y in combinations(w, 2))
        ch[w] = {"0": 0, "+": 1, "-": -1}[c] * (-1)**inv

def mask(xs):
    return sum(1 << x for x in xs)

def gp(x, y, z):
    return x == y == z == 0 or min(x, y, z) < 0 < max(x, y, z)

lines, rows, pair = [], [], {}
for a, b in combinations(I, 2):
    row = tuple(ch.get((a, b, j), 0) for j in I)
    line = tuple(j for j in I if not row[j])
    if line not in lines:
        lines.append(line)
        rows.append(row)
    u = lines.index(line)
    j = next(j for j in I if row[j])
    f = row[j] * rows[u][j]
    pair[a, b], pair[b, a] = (u, f), (u, -f)

# Independent enumeration: impose the three-term chirotope axiom in
# each rank-two contraction, joining the allowed local sign tables.
def bracket(s, i, j):
    u, f = pair[i, j]
    return f if s >> u & 1 else -f

tabs = []
for i in I:
    others = [j for j in I if j != i]
    scope = sorted({pair[i, j][0] for j in others})
    words = []
    for k in range(1 << len(scope)):
        s = mask(u for h, u in enumerate(scope) if k >> h & 1)
        if all(gp(ch[i,a,b] * bracket(s,i,c),
                  -ch[i,a,c] * bracket(s,i,b),
                  bracket(s,i,a) * ch[i,b,c])
               for a,b,c in combinations(others,3)):
            words.append(s)
    tabs.append((mask(scope), words))
sols, used = {0}, 0
while tabs:
    j = max(range(len(tabs)), key=lambda j: (tabs[j][0] & used).bit_count())
    scope, words = tabs.pop(j)
    sols = {v | w for v in sols for w in words if not (v ^ w) & used & scope}
    used |= scope
for s in sols:
    assert all(gp(bracket(s,a,b)*bracket(s,c,d),
                  -bracket(s,a,c)*bracket(s,b,d),
                  bracket(s,a,d)*bracket(s,b,c))
               for a,b,c,d in combinations(I,4))
    assert used ^ s in sols
reps = sorted(s for s in sols if s < (used ^ s))
assert len(sols) == 298 and len(reps) == 149

cl = [0,1,2,3,4,5,6,7,8,0,0,1]
n, U = 12, 4095
def inflate(x):
    return mask(j for j,c in enumerate(cl) if x >> c & 1)
old9 = [(mask(i for i in I if r[i]>0),mask(i for i in I if r[i]<0)) for r in rows]
old12 = [(inflate(p),inflate(m)) for p,m in old9]
# No conformal circuit of D iff the sign vector is a tope of D:
# recognize these by the conformal cocircuit decomposition in D.
acyclic = []
for p in range(512):
    covered = 0
    for a,b in old9:
        if p & (a|b) in (a,b):
            covered |= a|b
    if covered == 511:
        acyclic.append(inflate(p))
assert len(acyclic) == 58

# Bit k of subs[x] says k is a submask of x.
subs = [1]
for x in range(1,U+1):
    bit = x & -x
    y = subs[x ^ bit]
    subs.append(y | (y << bit))
univ = subs[U]
levels = [sum(1 << x for x in range(U+1) if x.bit_count()==3+j) for j in range(10)]
allbasis = [mask(t) for t in combinations(range(n),3)
            if ch.get(tuple(cl[j] for j in t),0)]
rank3support = 0
for b in allbasis:
    rank3support |= subs[U ^ b] << b
assert len(allbasis) == 163
conv = np.array([[comb(j,k)*(-1)**(j-k) if k <= j else 0 for k in range(10)]
                 for j in range(10)],dtype=np.int64)
blocks, feasible_counts = [], Counter()

for s in reps:
    # All primal cocircuits up to sign, specified by finite positive
    # and negative masks and sign at g. Orthogonality to these, not a
    # vertex-zeta construction, determines each dual face independently.
    coc = [(a,b,1 if s>>u&1 else -1) for u,(a,b) in enumerate(old12)]
    for i in I:
        a = inflate(mask(j for j in I if j!=i and bracket(s,i,j)<0))
        b = inflate(mask(j for j in I if j!=i and bracket(s,i,j)>0))
        coc.append((a,b,0))
    feasible = univ
    for a,b,g in coc:
        free = subs[U ^ (a|b)]
        if g >= 0:
            feasible &= ~(free << a)
        if g <= 0:
            feasible &= ~(free << b)
    feasible_counts[feasible.bit_count()] += 1
    top = [p for p in acyclic if feasible >> p & 1]
    assert len(top) == 20
    faces = []
    for p in top:
        good = univ
        for a,b,g in coc:
            same = (a & p) | (b & (U ^ p))
            opp = (b & p) | (a & (U ^ p))
            if g:
                good &= ~subs[U ^ (opp if g==1 else same)]
            else:
                good &= ~(subs[U ^ same] ^ subs[U ^ opp])
        assert good >> U & 1 and not good & ~rank3support
        faces.append(good)
    # Conjugate S_q by diag((-q)^|P+|): the resulting (P,Q) entry
    # is t^|Q+\P+| h(P intersect Q,t), t=q^2.
    block = np.zeros((20,20,10),dtype=np.int64)
    for i,p in enumerate(top):
        for j in range(i+1):
            q = top[j]
            agree = subs[U ^ (p^q)]
            f = faces[i] & agree
            assert f == faces[j] & agree
            if not f:
                continue
            d = (p^q).bit_count()
            counts = [(f & lev).bit_count() for lev in levels]
            assert d <= 9 and not any(counts[10-d:])
            h = (np.array(counts) @ conv)[:10-d]
            u, v = (q & ~p).bit_count(), (p & ~q).bit_count()
            block[i,j,u:u+len(h)] = h
            block[j,i,v:v+len(h)] = h
    blocks.append(block)

A = np.array(blocks)
polys, inv = np.unique(A.reshape(-1,10),axis=0,return_inverse=True)
ids = inv.reshape(len(reps),20,20)
polys = [tuple(map(int,row)) for row in polys]
ex = {2:4,3:7,4:2,5:2,6:1,12:13}
def rhs(t):
    return prod((sum(t**i for i in range(k)))**e for k,e in ex.items())

# The coefficient l1 norm of a determinant is at most the product
# of the row sums of the entry l1 norms (Leibniz, triangle inequality).
bound = max(prod(map(int,row)) for row in np.abs(A).sum(axis=(2,3))) + rhs(1)
points = [4]
j = 16
while prod(points) <= bound:
    points.append(j*j)
    j += 1
print("feasible tope counts:",dict(feasible_counts),"distinct entry polynomials:",len(polys))
print("absolute coefficient bound on determinant difference:",bound)
print("integer proof points t:",points,"product:",prod(points),flush=True)

def bareiss(a):
    prev = parity = 1
    for j in range(len(a)-1):
        if not a[j][j]:
            k = next((k for k in range(j+1,len(a)) if a[k][j]),None)
            if k is None:
                return 0
            a[k],a[j] = a[j],a[k]
            parity = -parity
        row = a[j]
        piv = row[j]
        for k in range(j+1,len(a)):
            other = a[k]
            y = other[j]
            for l in range(j+1,len(a)):
                other[l] = (piv*other[l]-y*row[l])//prev
        prev = piv
    return parity*a[-1][-1]

traces, certified = [], True
for t in points:
    vals = [sum(v*t**k for k,v in enumerate(f)) for f in polys]
    expect = rhs(t)
    for s,ix in zip(reps,ids):
        a = [[vals[k] for k in row] for row in ix]
        if t == 4:
            traces.append(sum(a[j][j] for j in range(20)))
        actual = bareiss(a)
        if actual != expect:
            print("MISMATCH mask,t,actual,predicted:",hex(s),t,actual,expect,flush=True)
            certified = False
            break
    if not certified:
        break
if certified:
    # A nonzero integer polynomial vanishing at all points is divisible
    # in Z[t] by their monic root product. Its lowest nonzero coefficient
    # is therefore divisible by prod(points), contradicting the bound.
    print("full polynomial identities certified:",len(reps),"up to reversal;",
          len(sols),"labeled localizations")
    print("integer det at q=2:",rhs(4),"residue:",rhs(4)%1000003,
          "trace min/max/distinct:",min(traces),max(traces),len(set(traces)))
```
