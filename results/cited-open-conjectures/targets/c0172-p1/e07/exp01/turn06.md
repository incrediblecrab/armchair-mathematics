```python
from collections import Counter
from itertools import combinations
from time import monotonic
from pysat.solvers import Minisat22

# Measure how close the nine-witness layout actually is to an obstruction.
# Both ear guards are mandatory, so CC is the only possible joint type.
start = monotonic()
outer = (5,4,3,2,1,0)
holes, base = [], []
for s in (0,6):
    for i in range(6):
        j = (i+1)%6
        a,b,c,d = s+i,s+j,s+6+j,s+6+i
        if s==6 and i in (0,3):
            holes.append((a,b,c,d))
        else:
            base.extend(((a,b,c),(a,c,d)))
base += [(12+i,12+(i+1)%6,18) for i in range(6)]
P = [0,1,2,3,4,11,17,16,10,9,8,14,13,7,6]
bridge = {(1,2,8),(2,9,8),(2,3,9)}
patch = [f for f in base if 7 in f or 10 in f or f in bridge]
outside = [f for f in base if f not in patch]
removed = {(0,7),(1,7),(1,8),(2,8),(2,9),(3,10),(4,10),(7,8),(7,14),(10,11),(10,17)}
added = {(1,6),(2,6),(3,6),(4,9),(4,16),(6,9),(6,13),(8,13),(9,13),(9,16),(11,16)}
def arcs(f):
    return zip(f,f[1:]+f[:1])
def edges(fs):
    return {tuple(sorted(e)) for f in fs for e in arcs(f)}
p = (edges(patch)-removed)|added
tri = outside+[f for f in combinations(P,3) if edges([f])<=p]
ear = sum(1<<j for j,f in enumerate(tri) if any(set(f)==set(q[:3]) for q in holes))
assert len(tri)==26 and ear.bit_count()==2

def graph(fs):
    darts = Counter(e for f in fs for e in arcs(f))
    assert all(u!=v and n==darts[v,u]==1 for (u,v),n in darts.items())
    vs = sorted({u for u,v in darts})
    assert vs==list(range(len(vs))) and len(vs)-len(darts)//2+len(fs)==2
    N = [{v for u,v in darts if u==w} for w in vs]
    for v in vs:
        link = {f[i-1]:f[(i+1)%len(f)] for f in fs for i,w in enumerate(f) if w==v}
        walked = set()
        u = next(iter(N[v]))
        while u not in walked:
            walked.add(u)
            u = link[u]
        assert walked==N[v]
    return N
N = graph([outer,*holes,*tri])
off = sorted(set(range(19)).difference(*holes))
inc = [sum(1<<j for j,f in enumerate(tri) if v in f) for v in off]
def bits(z):
    while z:
        b = z & -z
        yield b.bit_length()-1
        z ^= b
def X(v,c):
    return 4*v+c+1
def variables(n):
    cs = []
    for v in range(n):
        xs = [X(v,c) for c in range(4)]
        cs += [xs]+[[-a,-b] for a,b in combinations(xs,2)]
    return cs
def neq(a,b):
    return [[-X(a,c),-X(b,c)] for c in range(4)]
def diverse(ns,k):
    return [[X(v,c) for v in ns for c in S] for S in combinations(range(4),5-k)]
def word(s,n):
    pos = set(s.get_model())
    return tuple(next(c for c in range(4) if X(v,c) in pos) for v in range(n))

basecs = variables(19)
for a,x,b,y in holes:
    basecs += neq(a,x)+neq(a,b)+neq(x,b)
    basecs.extend([-X(x,c),X(y,c)] for c in range(4))
# A forced rainbow triple has precisely one representative with colors 0,1,2.
basecs += [[X(v,c)] for c,v in enumerate(holes[0][:3])]
rain = [sum((neq(a,b) for a,b in combinations(f,2)),[]) for f in tri]
div = [diverse(N[v],min(3,len(N[v]))) for v in off]
allg = (1<<26)-1
def count(g,U,cut=None):
    cs = basecs + [q for j in bits(g) for q in rain[j]] + [q for i in bits(U) for q in div[i]]
    n = 0
    with Minisat22(bootstrap_with=cs) as sat:
        while sat.solve():
            n += 1
            if cut is not None and n>=cut:
                return n
            w = word(sat,19)
            sat.add_clause([-X(v,c) for v,c in enumerate(w)])
    return n

# For fixed uncovered off-rim set U, guarding every face disjoint from U
# adds rainbow requirements without changing any neighborhood requirement.
# The resulting saturated mask therefore minimizes exterior map count at U.
M = 1<<len(off)
satmask = []
atleast = []
for U in range(M):
    g = allg
    for i in bits(U):
        g &= ~inc[i]
    satmask.append(g)
    assert g&ear==ear
    atleast.append(1<<((g & ~ear).bit_count()))
exact = atleast.copy()
for i in range(len(off)):
    for U in range(M):
        if not (U>>i)&1:
            exact[U] -= exact[U|1<<i]
assert min(exact)>=0 and sum(exact)==2**24
best = count(allg,0)
fullcount = best
mins = []
for U,num in enumerate(exact):
    if not num:
        continue
    g = satmask[U]
    assert sum(1<<i for i in range(len(off)) if not inc[i]&g)==U
    n = count(g,U,best+1)
    if n<best:
        best,mins = n,[]
    if n==best:
        mins.append(U)
print("forced-CC guard masks",sum(exact),"distinct attainable uncovered sets",sum(n>0 for n in exact),
      "fully guarded exterior orbits",fullcount,"minimum exterior orbits",best,
      "minimum labeled exterior maps",24*best,"saturated minimizers",len(mins),flush=True)
U = min(mins,key=lambda u:(satmask[u].bit_count(),u))
g = satmask[U]
print("minimum example uncovered",[off[i] for i in bits(U)],
      "guarded triangles",[tri[j] for j in bits(g)],"exterior triangular walks",tri,flush=True)

# Independent count on the actual filled graph. No rim tests, fixed colors,
# quotienting, or prior exterior clauses are used in this second encoding.
fs = []
guards = []
def addface(f,guard):
    if not guard:
        fs.append(f)
        return
    h = 21+len(guards)
    guards.append(h)
    fs.extend((u,v,h) for u,v in arcs(f))
for j,f in enumerate(tri):
    addface(f,(g>>j)&1)
for t,q in enumerate(holes,19):
    for a,b in arcs(q):
        addface((a,b,t),True)
Nf = graph([outer,*fs])
assert all(len(f)==3 for f in fs)
old = set(range(21))
G = set(guards)
cs = variables(21)
for h in guards:
    assert len(Nf[h])==3 and Nf[h]<=old
    for u,v in combinations(Nf[h],2):
        cs += neq(u,v)
for v in old:
    if not Nf[v]&G:
        cs += diverse(Nf[v],min(3,len(Nf[v])))

def extensions(w):
    # Once all non-guards are assigned, count ALL guard colors, not just
    # missing colors. Inclusion-exclusion removes the deficient old vertices.
    risks = []
    for v in old:
        seen = sum(1<<c for c in {w[u] for u in Nf[v]&old})
        if seen.bit_count() < min(3,len(Nf[v])):
            ix = tuple(h-21 for h in Nf[v]&G)
            assert ix and seen.bit_count()==2
            risks.append((seen,ix))
    masks = [15]*len(guards)
    def visit(i):
        if i==len(risks):
            n = 1
            for m in masks:
                n *= m.bit_count()
            return n
        total = visit(i+1)
        pair,ix = risks[i]
        saved = [masks[j] for j in ix]
        for j in ix:
            masks[j] &= pair
        if all(masks[j] for j in ix):
            total -= visit(i+1)
        for j,m in zip(ix,saved):
            masks[j] = m
        return total
    return visit(0)

raw = total = 0
weights = Counter()
with Minisat22(bootstrap_with=cs) as sat:
    while sat.solve():
        w = word(sat,21)
        n = extensions(w)
        assert n>0
        weights[n] += 1
        raw += 1
        total += n
        sat.add_clause([-X(v,c) for v,c in enumerate(w)])
assert raw==24*best
print("independent final graph |V|,|E|,bounded triangles",len(Nf),sum(map(len,Nf))//2,len(fs),
      "outer walk",outer,"raw labeled non-guard maps",raw,
      "guard-extension histogram (extensions: number of raw maps)",dict(sorted(weights.items())),
      "exact unrestricted valid four-color maps",total,
      "elapsed",round(monotonic()-start,2),flush=True)
```
