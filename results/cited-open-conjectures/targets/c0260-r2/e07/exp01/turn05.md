```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
from math import comb, prod
from hashlib import sha256
import time
from pysat.solvers import Solver

deadline = time.monotonic() + 245
cycles = [(0,5,7,4,11,14,9,10),(1,2,37,38,43,40,42,3,6),
          (8,13,15,12,17,22,24,21,16),(18,19,20,25,23),
          (26,31,29,32,27,28,33,30,35,36,41,39,34)]
def edge(a,b):
    return (min(a,b),max(a,b))
F = sorted(edge(v,c[i-1]) for c in cycles for i,v in enumerate(c))
M = [(0,1),(2,7),(3,5),(4,6),(8,9),(10,15),(11,13),(12,14),
     (16,20),(17,18),(19,28),(21,23),(22,25),(24,29),(26,27),
     (30,32),(31,33),(34,38),(35,40),(36,37),(39,42),(41,43)]
B8 = M[:7]+[(19,28)]
order = B8+[e for e in M if e not in B8]
T = cycles[0]
Tset = set(T)
inc = [[] for _ in range(44)]
for i,(u,v) in enumerate(F):
    inc[u].append(i)
    inc[v].append(i)

# The 8-cycle is a component of the fixed part from block 9 onward.
# Compute exactly when it can be recolored with all its matching edges
# 0, alternating F-edges 1, and the other four F-edges strong. Each
# exterior mate must have matching color 0 and one incident strong color.
def partial(rem):
    if not rem:
        yield ()
        return
    u,*tail = rem
    yield from partial(tail)
    for i,v in enumerate(tail):
        if (v-u)%8 not in (1,7):
            for q in partial(tail[:i]+tail[i+1:]):
                yield ((u,v),)+q

alternating = sorted({tuple(w[((i-parity)%8)//2] for i in range(8))
                      for parity in range(2) for w in product(range(4),repeat=4)
                      if all(w[j]!=w[j-1] for j in range(4))})
@lru_cache(None)
def allowed(k,j,c):
    span,n = 4**j,4**k
    eq = (((1<<span)-1)<<(c*span))*(((1<<n)-1)//((1<<(4*span))-1))
    return ((1<<n)-1)^eq

exceptional = []
local = Counter()
for q in partial(list(range(8))):
    ext = sorted(set(range(8))-{v for e in q for v in e})
    k = len(ext)
    whole = (1<<(4**k))-1
    missed = whole
    for a in alternating:
        if any(a[u]==a[v] for u,v in q):
            continue
        hit = whole
        for j,v in enumerate(ext):
            hit &= allowed(k,j,a[v])
        missed &= ~hit
        if not missed:
            break
    local[k,"states"] += 4**k
    local[k,"missed"] += missed.bit_count()
    if missed:
        mono = sum(1<<(c*sum(4**j for j in range(k))) for c in range(4))
        assert k==4 and missed==mono, (q,k,missed.bit_count())
        exceptional.append(tuple(edge(T[u],T[v]) for u,v in q))
print("8-cycle table (external ports, tested, missed by alternating scheme):",
      [(k,local[k,"states"],local[k,"missed"]) for k in range(0,9,2)])
print("exceptional internal chord matchings; only monochrome exterior fails:",exceptional,flush=True)

def components(vertices,edges):
    adj = {v:set() for v in vertices}
    for u,v in edges:
        adj[u].add(v)
        adj[v].add(u)
    out,rest = [],set(vertices)
    while rest:
        a = min(rest)
        seen,stack = {a},[a]
        while stack:
            new = adj[stack.pop()]-seen
            stack.extend(new)
            seen.update(new)
        out.append(seen)
        rest -= seen
    return out

# Inclusion-exclusion over forbidden F-edges. Their graph on any
# subset of free vertices consists solely of paths and cycles.
def legal_count(vertices):
    n = len(vertices)
    if n%2:
        return 0
    es = [e for e in F if set(e)<=vertices]
    pol = [1]
    for c in components(vertices,es):
        h = len(c)
        cyclic = sum(u in c for u,v in es)==h
        cp = [comb(h-j,j) if not cyclic else h*comb(h-j,j)//(h-j)
              for j in range(h//2+1)]
        out = [0]*(len(cp)+len(pol)-1)
        for i,a in enumerate(cp):
            for j,b in enumerate(pol):
                out[i+j] += a*b
        pol = out
    return sum((-1)**j*t*prod(range(1,n-2*j,2)) for j,t in enumerate(pol))

def profile(m,col):
    es = F+m
    assert len(set(es))==66 and sorted(v for e in m for v in e)==list(range(44))
    assert set(col)==set(es) and all(0<=c<6 for c in col.values())
    for c in range(6):
        group = [e for e in es if col[e]==c]
        ends = {v for e in group for v in e}
        assert len(ends)==2*len(group)
        if c>=2:
            assert sum(u in ends and v in ends for u,v in es)==len(group)
    p = tuple(next(col[e] for e in m if v in e) for v in range(44))
    A = tuple(sum(1<<col[F[i]] for i in inc[v] if col[F[i]]>=2) for v in range(44))
    assert all(p[u]==p[v] and not A[u]&A[v] for u,v in m)
    return p,A

W = []
oldfixed = sorted(set(M)-set(B8))
for m,w in [
    (M,"423013110321002150413102101040310242131003150412103101002410321010"),
    (oldfixed+[(0,1),(2,3),(4,5),(6,7),(8,9),(10,11),(13,19),(15,28)],
     "354210143023100431201031012104031042131003150412103101002410321010"),
    (oldfixed+[(0,11),(1,8),(2,9),(3,15),(4,5),(6,10),(7,13),(19,28)],
     "140120041050152001413101230105341020310100311542101300410021310210")]:
    W.append(profile(m,dict(zip(sorted(F+m),map(int,w),strict=True))))

def x(slot,c):
    return 1+6*slot+c
def coloring_solver(fixed,V,P):
    cnf = []
    for i in range(88):
        xs = [x(i,c) for c in range(6)]
        cnf.append(xs)
        cnf.extend([-a,-b] for a,b in combinations(xs,2))
    for v in range(44):
        for a,b in combinations(inc[v]+[44+v],2):
            cnf.extend([-x(a,c),-x(b,c)] for c in range(6))
    for i,(u,v) in enumerate(F):
        for a in [s for s in inc[u] if s!=i]+[44+u]:
            for b in [s for s in inc[v] if s!=i]+[44+v]:
                cnf.extend([-x(a,c),-x(b,c)] for c in range(2,6))
    sel = {e:529+i for i,e in enumerate(P)}
    for u,v in fixed+P:
        g = [-sel[u,v]] if (u,v) in sel else []
        for c in range(6):
            a,b = x(44+u,c),x(44+v,c)
            cnf.extend([g+[-a,b],g+[a,-b]])
        for a in inc[u]:
            for b in inc[v]:
                cnf.extend(g+[-x(a,c),-x(b,c)] for c in range(2,6))
    single = {v:529+len(P)+i for i,v in enumerate(V)}
    for v in V:
        cnf.append([-single[v]]+[x(i,1) for i in inc[v]])
    return Solver(name="g4",bootstrap_with=cnf),sel,single

def stage(b):
    B = order[:b]
    fixed = sorted(set(M)-set(B))
    V = sorted(v for e in B for v in e)
    Y = sorted(set(V)-Tset)
    P = sorted(set(combinations(V,2))-set(F))
    comp = components(range(44),F+fixed)
    assert Tset in comp
    full = (1<<len(comp))-1
    @lru_cache(None)
    def total(s):
        return legal_count({v for i,c in enumerate(comp) if s>>i&1 for v in c if v in V})
    @lru_cache(None)
    def conn(s):
        n = total(s)
        t = (s-1)&s
        while t:
            if t & (s&-s):
                n -= conn(t)*total(s^t)
            t = (t-1)&s
        return n
    C = conn(full)
    print("STAGE / last added / legal / connected / fixed-component sizes:",
          b,B[-1],total(full),C,list(map(len,comp)),flush=True)

    z = {e:i+1 for i,e in enumerate(P)}
    y = {v:len(P)+i+1 for i,v in enumerate(V)}
    g = Solver(name="m22")
    for v in V:
        vs = [z[e] for e in P if v in e]
        g.add_clause(vs)
        for a,d in combinations(vs,2):
            g.add_clause([-a,-d])
        cross = [z[e] for e in P if v in e and len(set(e)&Tset)==1]
        g.add_clause([-y[v]]+cross)
        for a in cross:
            g.add_clause([-a,y[v]])
    for t in range(1,full,2):
        side = {v for i,c in enumerate(comp) if t>>i&1 for v in c}
        g.add_clause([z[u,v] for u,v in P if (u in side)!=(v in side)])
    top = max(y.values())+1
    suspect = top
    flags = []
    for q in exceptional:
        top+=1
        flags.append(top)
        for e in q:
            g.add_clause([-top,z[e]])
        for v in Tset-{v for e in q for v in e}:
            g.add_clause([-top,y[v]])
    g.add_clause([-suspect]+flags)

    def block(pr):
        nonlocal top
        p,A = pr
        def bad(u,v):
            return p[u]!=p[v] or bool(A[u]&A[v])
        assert all(not bad(*e) for e in fixed)
        # Exact reuse test for the original, unrestricted witness.
        g.add_clause([z[e] for e in P if bad(*e)])
        # Also permit the independently tabulated recolorings of C8.
        # If no bad exterior pair/port is selected, non-extension
        # requires exceptional chords AND all four exterior masks equal.
        good = [v for v in Y if p[v]==0 and A[v].bit_count()==1]
        D = [z[u,v] for u,v in P if u not in Tset and v not in Tset and bad(u,v)]
        D += [y[v] for v in Y if v not in good]
        top+=1
        g.add_clause([-top]+D)
        g.add_clause([top,suspect])
        for v,w in combinations(good,2):
            if A[v]!=A[w]:
                g.add_clause([top,-y[v],-y[w]])

    for pr in W:
        block(pr)
    s,sel,single = coloring_solver(fixed,V,P)
    digest = sha256()
    stats = Counter()
    inherited = len(W)
    def save(m,typ):
        pos = set(k for k in s.get_model() if k>0)
        cols = [next(c for c in range(6) if x(i,c) in pos) for i in range(88)]
        assert all(cols[44+u]==cols[44+v] for u,v in m)
        col = dict(list(zip(F,cols[:44]))+[(e,cols[44+e[0]]) for e in m])
        pr = profile(m,col)
        block(pr)
        W.append(pr)
        w = ''.join(str(col[e]) for e in sorted(col))
        digest.update(repr((tuple(sorted(m)),w)).encode()+b'\n')
        stats[typ]+=1
        if stats[typ]==1 and typ=="unrestricted":
            print("first escaped graph: free matching and verified lex word:",
                  sorted(set(m)-set(fixed)),w,flush=True)

    exhausted = False
    while time.monotonic()<deadline:
        g.conf_budget(12000)
        ans = g.solve_limited()
        if ans is None:
            continue
        if not ans:
            exhausted = True
            break
        pos = set(t for t in g.get_model() if t>0)
        r = [e for e in P if z[e] in pos]
        m = fixed+r
        assert len(components(range(44),F+m))==1
        # Audit that no ordinary reuse blocker accidentally admitted this graph.
        assert all(any(p[u]!=p[v] or A[u]&A[v] for u,v in r) for p,A in W)
        ass = [sel[e] for e in r]
        if not s.solve(assumptions=ass):
            print("PENDING INDEPENDENT UNSAT CERTIFICATE: F =",F,"M' =",sorted(m),flush=True)
            break
        save(m,"unrestricted")
        crossY = {v for e in r if len(set(e)&Tset)==1 for v in e if v not in Tset}
        zero = [x(44+v,0) for v in V]
        if not s.solve(assumptions=ass+zero):
            zero = [x(44+v,0) for v in sorted(Tset|crossY)]
        if s.solve(assumptions=ass+zero):
            prefs = sorted(Y,key=lambda v:(v in crossY,v))
            while not s.solve(assumptions=ass+zero+[single[v] for v in prefs]):
                core = set(s.get_core())
                prefs.remove(next(v for v in prefs if single[v] in core))
            save(m,"wide")
        if stats["unrestricted"] in (50,200,500):
            print("new graphs individually SAT:",stats["unrestricted"],flush=True)
    s.delete()
    g.delete()
    print("FINAL block / exhausted / connected certified if exhausted / inherited / new witnesses / SHA256:",
          b,exhausted,C if exhausted else None,inherited,dict(stats),digest.hexdigest(),flush=True)
    return exhausted

for b in range(10,23):
    if time.monotonic()>=deadline or not stage(b):
        break
```
