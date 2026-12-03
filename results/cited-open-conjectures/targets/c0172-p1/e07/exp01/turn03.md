```python
from itertools import combinations
from collections import Counter, deque
from time import monotonic
from pysat.solvers import Minisat22

# Include interacting flips: a later flip can remove an edge of a triangle
# created by an earlier flip. Deduplicate by oriented faces, not isomorphism.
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
edges = list(combinations(V,2))
eb = {}
star = [0]*19
for i,(a,b) in enumerate(edges):
    bit = 1<<i
    eb[a,b] = eb[b,a] = bit
    star[a] |= bit
    star[b] |= bit
fb, face = {}, []
for a,b,c in combinations(V,3):
    for u,v,w in ((a,b,c),(a,c,b)):
        bit = 1<<len(face)
        fb[u,v,w] = fb[v,w,u] = fb[w,u,v] = bit
        face.append((u,v,w))
def bits(n):
    while n:
        p = n & -n
        yield p.bit_length()-1
        n ^= p
def arcs(f):
    return zip(f,f[1:]+f[:1])
F0 = sum(fb[f] for f in base)
E0 = sum({eb[u,v] for f in [outer,*holes,*base] for u,v in arcs(f)})
def moves(F,E):
    darts = {}
    for j in bits(F):
        a,b,c = face[j]
        for u,v,w in ((a,b,c),(b,c,a),(c,a,b)):
            if (v,u) in darts:
                k,t = darts[v,u]
                if w!=t and not E & eb[w,t]:
                    yield (F ^ (1<<j) ^ (1<<k) ^ fb[w,u,t] ^ fb[t,v,w],
                           E ^ eb[u,v] ^ eb[w,t])
            else:
                darts[u,v] = (j,w)
def geometry(F,E):
    tri = [face[j] for j in bits(F)]
    A = Counter(e for f in [outer,*holes,*tri] for e in arcs(f))
    assert len(tri)==26 and len(A)==92 and all(n==A[v,u]==1 for (u,v),n in A.items())
    assert sum({eb[e] for e in A})==E
    return tri,[tuple(u for u in V if (v,u) in A) for v in V]

def X(v,c):
    return 1+4*v+c
palette = range(4)
fixed = []
for v in V:
    xs = [X(v,c) for c in palette]
    fixed += [xs]+[[-a,-b] for a,b in combinations(xs,2)]
def neq(u,v):
    return [[-X(u,c),-X(v,c)] for c in palette]
for h,q in enumerate(holes,77):
    for u,v in arcs(q):
        fixed += neq(u,v)
    a,x,b,y = q
    for c in palette:
        fixed += [[-h,-X(a,c),X(b,c)],[h,-X(x,c),X(y,c)]]
# Valid since these two vertices must differ on every fillable rim.
fixed += [[X(6,0)],[X(7,1)]]
def readword(sat):
    pos = set(sat.get_model())
    return tuple(next(c for c in palette if X(v,c) in pos) for v in V)
def profile(w,tri,N):
    for q in holes:
        a,x,b,y = (w[v] for v in q)
        assert all(w[u]!=w[v] for u,v in arcs(q)) and (a==b or x==y)
    bad = [j for j,f in enumerate(tri) if len({w[v] for v in f})<3]
    deficit = [v for v in off if len({w[u] for u in N[v]})<min(3,len(N[v]))]
    return bad,deficit
def dynamic(ns):
    return [[X(u,c) for u in ns for c in S]
            for S in combinations(palette,5-min(3,len(ns)))]
def analyze(F,E):
    tri,N = geometry(F,E)
    R = list(range(79,79+len(tri)))
    D = {v:79+len(R)+i for i,v in enumerate(off)}
    flags = R+list(D.values())
    cs = list(fixed)
    for r,f in zip(R,tri):
        for u,v in combinations(f,2):
            cs.extend([-r,*p] for p in neq(u,v))
    for v in off:
        cs.extend([-D[v],*p] for p in dynamic(N[v]))
    with Minisat22(bootstrap_with=cs) as sat:
        sat.set_phases(flags)
        if sat.solve(assumptions=flags):
            w = readword(sat)
            assert profile(w,tri,N)==([],[])
            return [(w,[],[])],None
        # Exact unrestricted fallback. H[v] means no incident face was guarded.
        m = len(tri)
        H = {v:m+i+1 for i,v in enumerate(off)}
        inc = {v:[j for j,f in enumerate(tri) if v in f] for v in off}
        cert = []
        with Minisat22() as design:
            for v,js in inc.items():
                for j in js:
                    design.add_clause([-H[v],-(j+1)])
                design.add_clause([H[v],*[j+1 for j in js]])
            while design.solve():
                pos = set(design.get_model())
                chosen = [j for j in range(m) if j+1 in pos]
                req = [R[j] for j in chosen]+[D[v] for v in off if H[v] in pos]
                if not sat.solve(assumptions=req):
                    return cert,chosen
                w = readword(sat)
                bad,df = profile(w,tri,N)
                keep = set(flags)-{R[j] for j in bad}-{D[v] for v in df}
                assert set(req)<=keep
                for f in list(D.values())+R:
                    if f not in keep and sat.solve(assumptions=sorted(keep|{f})):
                        w = readword(sat)
                        bad,df = profile(w,tri,N)
                        keep = set(flags)-{R[j] for j in bad}-{D[v] for v in df}
                assert not set(chosen).intersection(bad)
                assert all(set(chosen).intersection(inc[v]) for v in df)
                cert.append((w,bad,df))
                design.add_clause([j+1 for j in bad]+[H[v] for v in df])
        return cert,None

# Recheck previous witnesses cheaply on each new edge set. "All faces
# rainbow" is only a sufficient fast path; failure goes to unrestricted SAT.
pool = deque(maxlen=400)
def signature(w):
    mono = sum(eb[a,b] for a,b in edges if w[a]==w[b])
    seen = [[sum(eb[v,u] for u in V if u!=v and w[u]==c)
             for c in palette if c!=w[v]] for v in off]
    return mono,seen
def reused(E):
    for mono,seen in pool:
        if mono & E:
            continue
        if all(all(E&m for m in masks) or
               sum(bool(E&m) for m in masks)>=min(3,(E&star[v]).bit_count())
               for v,masks in zip(off,seen)):
            return True
    return False

layer = {F0:E0}
visited = {F0}
cum = 0
hard = 0
for depth in range(5):
    hist = Counter()
    reuse = 0
    for F,E in layer.items():
        if reused(E):
            hist[1] += 1
            reuse += 1
        else:
            cert,candidate = analyze(F,E)
            if candidate is not None:
                tri,N = geometry(F,E)
                print("CANDIDATE",depth,"triangles",tri,"outer",outer,"holes",holes,
                      "guard indices",candidate,flush=True)
                raise SystemExit
            hist[len(cert)] += 1
            if len(cert)==1:
                w,bad,df = cert[0]
                assert bad==df==[]
                pool.appendleft(signature(w))
            elif len(cert)>hard:
                hard = len(cert)
                print("interacting example depth",depth,"removed",
                      [edges[j] for j in bits(E0 & ~E)],"added",
                      [edges[j] for j in bits(E & ~E0)],"triangles",geometry(F,E)[0],
                      "cover",[("".join(map(str,w)),bad,df) for w,bad,df in cert],flush=True)
        if monotonic()-start>235:
            print("PARTIAL completed previous layers",cum,"at distance",depth,
                  "tested",sum(hist.values()),"of",len(layer),"cover sizes",dict(hist),flush=True)
            raise SystemExit
    assert sum(hist.values())==len(layer)
    cum += len(layer)
    print("minimum sequential flip distance",depth,"layouts",len(layer),
          "cover sizes",dict(sorted(hist.items())),"pool hits",reuse,
          "cumulative",cum,"elapsed",round(monotonic()-start,2),flush=True)
    if depth<4:
        nxt = {}
        for F,E in layer.items():
            for G,B in moves(F,E):
                if G not in visited:
                    nxt[G] = B
                    visited.add(G)
        layer = nxt
print("complete distance<=4; labeled layout-mask pairs",cum*2**26,
      "new layouts beyond simultaneous search",cum-sum([1,32,446,3560,18003]),flush=True)
```
