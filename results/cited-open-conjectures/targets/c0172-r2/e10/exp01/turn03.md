```python
from itertools import combinations, permutations
from collections import defaultdict, Counter
from time import monotonic
from pysat.solvers import Minisat22

start = monotonic()
def faces(s):
    return tuple(sorted(tuple(sorted(int(c,16) for c in f)) for f in s.split()))
L = faces("019 089 126 167 179 236 345 356 789")
R = faces("01c 123 13b 1bc 347 37b 456 467 78b 89b 9ab")
LM = set(L)-set(faces("089 789"))
RM = set(R)-set(faces("01c 1bc"))
C = range(4)
S = tuple(range(8))
old = tuple(map(int,"01201232"))
def string(a):
    return ''.join(map(str,a))
def inc(F):
    E = defaultdict(list)
    for f in F:
        for e in combinations(f,2):
            E[e].append(f)
    return E
def data(F):
    n = 1+max(map(max,F))
    N,I = [set() for _ in range(n)], [[] for _ in range(n)]
    for i,f in enumerate(F):
        for v in f:
            N[v].update(u for u in f if u!=v)
            I[v].append(i)
    return n,N,I
def x(v,c):
    return 4*v+c+1
def one(n):
    return [[x(v,c) for c in C] for v in range(n)]+[
        [-x(v,c),-x(v,d)] for v in range(n) for c,d in combinations(C,2)]
def bound(neighbors):
    return [[x(u,c) for u in neighbors for c in C if c not in p]
            for p in combinations(C,min(3,len(neighbors))-1)]
def rgb(f):
    return [[-x(u,c),-x(v,c)] for u,v in combinations(f,2) for c in C]
def assignment(s,n):
    m = set(s.get_model())
    return tuple(next(c for c in C if x(v,c) in m) for v in range(n))
def language(F,M):
    n,N,I = data(F)
    cnf = one(n)
    for f in M:
        cnf.extend(rgb(f))
    for v in range(8,n):
        if not any(F[i] in M for i in I[v]):
            cnf.extend(bound(N[v]))
    for v in S:
        for c in (1,2,3):
            cnf.append([-x(v,c)]+[x(u,c-1) for u in range(v)])
    out = {}
    with Minisat22(bootstrap_with=cnf) as s:
        while s.solve():
            a = assignment(s,n)
            out[a[:8]] = a[8:]
            s.add_clause([-x(v,a[v]) for v in S])
    return out
left,right = language(L,LM),language(R,RM)
assert len(left)==32 and len(right)==56 and set(left)&set(right)=={old}
assert set(S)<=set.union(*map(set,LM))
words = sorted(left)
print("baseline",len(left),len(right),string(old),flush=True)

rim = {(i,i+1) for i in range(12)}|{(0,12)}
forbid = {e for e in inc(L) if max(e)<8}-{(i,i+1) for i in range(7)}
def tri(*v):
    return tuple(sorted(v))
def canon(fs,n):
    # The ordered seam fixes the orientation of the rim, so fixes its 13 vertices.
    if n<=14:
        return tuple(sorted(fs))
    best = None
    for p in permutations(range(13,n)):
        h = (*range(13),*p)
        z = tuple(sorted(tri(h[a],h[b],h[c]) for a,b,c in fs))
        if best is None or z<best:
            best=z
    return best
def edits(F):
    E,fs,n = inc(F),set(F),1+max(map(max,F))
    for a,b,c in F:
        yield canon((fs-{(a,b,c)})|{tri(a,b,n),tri(b,c,n),tri(c,a,n)},n+1)
    for (u,v),around in E.items():
        if len(around)==1:
            continue
        f,g = around
        a, = set(f)-{u,v}
        b, = set(g)-{u,v}
        rest = fs-{f,g}
        if tri(a,b) not in E:
            yield canon(rest|{tri(a,b,u),tri(a,b,v)},n)
        yield canon(rest|{tri(n,u,a),tri(n,v,a),tri(n,u,b),tri(n,v,b)},n+1)
levels = [[R]]
seen = {R}
for d in range(1,4):
    nxt = {H for F in levels[-1] for H in edits(F)}-seen
    levels.append(sorted(nxt))
    seen.update(nxt)
def legal(F):
    E = inc(F)
    assert {e for e,fs in E.items() if len(fs)==1}==rim
    assert all(len(fs) in (1,2) for fs in E.values())
    assert max(map(max,F))+1-len(E)+len(F)==1
    return not (E.keys() & forbid)
legal_levels = [[F for F in lev if legal(F)] for lev in levels]
for d,lev in enumerate(legal_levels):
    print("inventory",d,len(levels[d]),len(lev),sorted(Counter(map(len,lev)).items()),
          sum(1<<len(F) for F in lev),flush=True)

def direct(F,M,a):
    # Build the actual final graph, with disjoint local names and explicit guards.
    n = len(a)
    h = tuple(range(8))+(n,n+1)
    lf = [tuple(h[v] for v in f) for f in L]
    marks = [tuple(h[v] for v in f) for f in sorted(LM)]+[F[j] for j in M]
    colors = list(a)+list(left[a[:8]])
    N = [set() for _ in range(len(colors)+len(marks))]
    def edge(u,v):
        N[u].add(v); N[v].add(u)
    for f in list(F)+lf:
        for u,v in combinations(f,2):
            edge(u,v)
    for f in marks:
        used = {colors[v] for v in f}
        assert len(used)==3
        v = len(colors)
        colors.append(next(iter(set(C)-used)))
        for u in f:
            edge(v,u)
    assert all(len({colors[u] for u in ns})>=min(3,len(ns)) for ns in N)

shift = None
def cover(F):
    global shift
    n,N,I = data(F)
    nf = len(F)
    J = tuple(range(nf))
    V = tuple(range(8,n))
    # Inner SAT: positive assumptions can demand face rainbows or vertex bounds.
    q = [4*n+1+i for i in range(len(words))]
    r = [q[-1]+1+i for i in J]
    g = {v:r[-1]+1+i for i,v in enumerate(V)}
    cnf = one(n)+[q]
    for b,w in zip(q,words):
        cnf.extend([[-b,x(v,w[v])] for v in S])
    for j in J:
        cnf.extend([[-r[j]]+cl for cl in rgb(F[j])])
    for v in V:
        cnf.extend([[-g[v]]+cl for cl in bound(N[v])])
    # Outer SAT: m_j marks a face; z_v iff no incident face is marked.
    m = [j+1 for j in J]
    z = {v:nf+1+i for i,v in enumerate(V)}
    outer = []
    for v in V:
        outer.extend([[-z[v],-m[j]] for j in I[v]])
        outer.append([z[v]]+[m[j] for j in I[v]])
    k = 0
    with Minisat22(bootstrap_with=cnf) as inner, Minisat22(bootstrap_with=outer) as outer_s:
        inner.set_phases(r+list(g.values()))
        outer_s.set_phases(m)
        while outer_s.solve():
            model = set(outer_s.get_model())
            M = {j for j in J if m[j] in model}
            assert k or len(M)==nf
            req = [g[v] for v in V if M.isdisjoint(I[v])]
            rm = [r[j] for j in sorted(M)]
            if k==0 and inner.solve(assumptions=r+list(g.values())):
                pass
            elif inner.solve(assumptions=r+req):
                pass
            elif M!=set(J) and inner.solve(assumptions=rm+list(g.values())):
                pass
            elif not inner.solve(assumptions=rm+req):
                print("NO TRANSFER",F,"mark",sorted(M),flush=True)
                return None
            a = assignment(inner,n)
            badfaces = [j for j in J if len({a[v] for v in F[j]})!=3]
            B = [v for v in V if len({a[u] for u in N[v]})<min(3,len(N[v]))]
            assert a[:8] in left and M.isdisjoint(badfaces)
            assert all(not M.isdisjoint(I[v]) for v in B)
            direct(F,M,a)
            if shift is None and a[:8]!=old and not inner.solve(
                    assumptions=rm+req+[x(v,old[v]) for v in S]):
                shift = (F,sorted(M),string(a),string(left[a[:8]]))
                print("old word impossible but rescued:",shift,flush=True)
            outer_s.add_clause([m[j] for j in badfaces]+[z[v] for v in B])
            k += 1
    return k

for d,lev in enumerate(legal_levels):
    hist = Counter()
    count = mass = 0
    for F in lev:
        k = cover(F)
        if k is None:
            raise SystemExit
        hist[k] += 1
        count += 1
        mass += 1<<len(F)
        if monotonic()-start>273:
            print("STOP depth",d,"completed prefix",count,"mass",mass,"hist",sorted(hist.items()),flush=True)
            raise SystemExit
    print("PASS depth",d,"cores",count,"markings",mass,"witnesses",
          sum(i*j for i,j in hist.items()),"hist",sorted(hist.items()),
          "elapsed",round(monotonic()-start,1),flush=True)
```
