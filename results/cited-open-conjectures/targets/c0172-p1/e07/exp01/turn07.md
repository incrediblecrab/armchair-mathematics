```python
from collections import Counter, defaultdict, deque
from functools import cache
from itertools import combinations
from time import monotonic
from pysat.solvers import Minisat22

# Remove the forced-ear restriction: enumerate EVERY simple retriangulation
# of the same 15-gon, including interacting flips that remove both ears.
start = monotonic()
V = range(19)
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
off = sorted(set(V).difference(*holes))
bridge = {(1,2,8),(2,9,8),(2,3,9)}
patch = [f for f in base if 7 in f or 10 in f or f in bridge]
outside = [f for f in base if f not in patch]

def arcs(f):
    return zip(f,f[1:]+f[:1])
darts = {e for f in patch for e in arcs(f)}
succ = {a:b for a,b in darts if (b,a) not in darts}
P = [min(succ)]
while succ[P[-1]]!=P[0]:
    P.append(succ[P[-1]])
assert len(P)==len(set(P))==len(succ)==15
edges = list(combinations(V,2))
eb = {}
for j,(u,v) in enumerate(edges):
    eb[u,v] = eb[v,u] = 1<<j
def em(fs):
    return sum({eb[e] for f in fs for e in arcs(f)})
fixedE = em([outer,*holes,*outside])
forbid = fixedE & ~em([P])
assert not any(eb[7,v]&forbid for v in P if v!=7)
E0 = em([outer,*holes,*base])
@cache
def polygons(i,j):
    b = eb[P[i],P[j]]
    if b&forbid:
        return ()
    if i+1==j:
        return (b,)
    return tuple(b|x|y for k in range(i+1,j)
                 for x in polygons(i,k) for y in polygons(k,j))
ranks = defaultdict(list)
for p in polygons(0,len(P)-1):
    ranks[(E0&~(fixedE|p)).bit_count()].append(p)
n = sum(map(len,ranks.values()))
polygons.cache_clear()
print("polygon",P,"forbidden exterior diagonals",[e for e in edges if eb[e]&forbid],
      "layouts by original diagonals replaced",{k:len(L) for k,L in sorted(ranks.items())},
      "total",n,flush=True)

choices = [(f,em([f])) for f in combinations(P,3)]
def geometry(p):
    tri = outside+[f for f,b in choices if p&b==b]
    A = Counter(e for f in [outer,*holes,*tri] for e in arcs(f))
    assert len(tri)==26 and len(A)==92 and all(u!=v and k==A[v,u]==1 for (u,v),k in A.items())
    N = {v:tuple(u for a,u in A if a==v) for v in off}
    return tri,N

def X(v,c):
    return 1+4*v+c
fixed = []
def neq(u,v):
    return [[-X(u,c),-X(v,c)] for c in range(4)]
for v in V:
    xs = [X(v,c) for c in range(4)]
    fixed += [xs]+[[-u,-v] for u,v in combinations(xs,2)]
for h,q in enumerate(holes,77):
    a,x,b,y = q
    for u,v in arcs(q):
        fixed += neq(u,v)
    for c in range(4):
        fixed += [[-h,-X(a,c),X(b,c)],[h,-X(x,c),X(y,c)]]
fixed += [[X(6,0)],[X(7,1)]]  # Global permutation on an always-dichromatic edge.

def analyze(p):
    tri,N = geometry(p)
    R = list(range(79,105))
    D = {v:105+i for i,v in enumerate(off)}
    flags = R+list(D.values())
    inc = {v:[j for j,f in enumerate(tri) if v in f] for v in off}
    cs = list(fixed)
    for r,f in zip(R,tri):
        for u,v in combinations(f,2):
            cs.extend([-r,*pair] for pair in neq(u,v))
    for v in off:
        for S in combinations(range(4),5-min(3,len(N[v]))):
            cs.append([-D[v]]+[X(u,c) for u in N[v] for c in S])
    with Minisat22(bootstrap_with=cs) as sat:
        sat.set_phases(flags)
        def witness():
            pos = set(sat.get_model())
            w = tuple(next(c for c in range(4) if X(v,c) in pos) for v in V)
            for q in holes:
                a,x,b,y = (w[v] for v in q)
                assert a!=x and x!=b and b!=y and y!=a and (a==b or x==y)
            bad = [j for j,f in enumerate(tri) if len({w[v] for v in f})<3]
            df = [v for v in off if len({w[u] for u in N[v]})<min(3,len(N[v]))]
            return w,bad,df
        if sat.solve(assumptions=flags):
            w,bad,df = witness()
            assert bad==df==[]
            return [(w,bad,df)],None
        H = {v:27+i for i,v in enumerate(off)}
        cert = []
        with Minisat22() as mask:
            for v,js in inc.items():
                for j in js:
                    mask.add_clause([-H[v],-j-1])
                mask.add_clause([H[v],*[j+1 for j in js]])
            while mask.solve():
                pos = set(mask.get_model())
                g = [j for j in range(26) if j+1 in pos]
                req = [R[j] for j in g]+[D[v] for v in off if H[v] in pos]
                if not sat.solve(assumptions=req):
                    return cert,g
                w,bad,df = witness()
                keep = set(flags)-{R[j] for j in bad}-{D[v] for v in df}
                assert set(req)<=keep
                for flag in list(D.values())+R:
                    if flag not in keep and sat.solve(assumptions=sorted(keep|{flag})):
                        w,bad,df = witness()
                        keep = set(flags)-{R[j] for j in bad}-{D[v] for v in df}
                assert not set(bad).intersection(g) and all(set(g).intersection(inc[v]) for v in df)
                cert.append((w,bad,df))
                mask.add_clause([j+1 for j in bad]+[H[v] for v in df])
        return cert,None

pool = deque(maxlen=400)
stars = [sum(eb[v,u] for u in V if u!=v) for v in off]
def signature(w):
    mono = sum(eb[e] for e in edges if w[e[0]]==w[e[1]])
    seen = [tuple(sum(eb[v,u] for u in V if u!=v and w[u]==c)
                  for c in range(4) if c!=w[v]) for v in off]
    return mono,seen
def reused(E):
    for mono,seen in pool:
        if mono & E:
            continue
        if all((bool(E&a)+bool(E&b)+bool(E&c))>=min(3,(E&s).bit_count())
               for (a,b,c),s in zip(seen,stars)):
            return True
    return False

# These are the two specific exterior ears that individually force type C
# if guarded. Distinguish their presence from arbitrary polygon ears.
earbits = [eb[q[0],q[2]] for q in holes]
hist = [Counter() for _ in range(3)]
hits = done = 0
hard = [0]*3
for k,L in sorted(ranks.items()):
    rank = Counter()
    for p in L:
        E = p|fixedE
        ne = sum(bool(b&p) for b in earbits)
        if reused(E):
            t = 1
            hits += 1
        else:
            cert,g = analyze(p)
            if g is not None:
                tri,_ = geometry(p)
                print("CANDIDATE outer",outer,"holes",holes,"triangles",tri,"guard indices",g,flush=True)
                raise SystemExit
            t = len(cert)
            if t==1:
                w,bad,df = cert[0]
                assert bad==df==[]
                pool.appendleft(signature(w))
            if t>hard[ne]:
                hard[ne] = t
                if t>=5:
                    print("new greedy cover record",t,"specific ears",ne,
                          "removed",[e for e in edges if eb[e]&E0&~E],
                          "added",[e for e in edges if eb[e]&E&~E0],flush=True)
        rank[t]+=1
        hist[ne][t]+=1
        done+=1
        if monotonic()-start>235:
            print("PARTIAL",done,"of",n,"current rank",k,"cover histograms by ear count",
                  [dict(sorted(h.items())) for h in hist],flush=True)
            raise SystemExit
    print("replaced",k,"cover sizes",dict(sorted(rank.items())),
          "elapsed",round(monotonic()-start,2),flush=True)
assert done==n and sum(hist[2].values())==53242
print("COMPLETE",n,"layouts",n*2**26,"labeled layout-mask pairs",
      "cover histograms for 0,1,2 specific ears",[dict(sorted(h.items())) for h in hist],
      "pool hits",hits,flush=True)
```
