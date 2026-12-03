```python
from itertools import combinations, product
from collections import Counter
from time import monotonic
from pysat.solvers import Minisat22

# Vertices 0..5, 6..11, 12..17 are the three rings, outside in.
# Walks are oriented so that each directed edge occurs in exactly one walk.
outer = tuple(reversed(range(6)))
cells = []
holes = []
for k in (0, 6):
    for i in range(6):
        j = (i + 1) % 6
        q = (k+i, k+j, k+6+j, k+6+i)
        (holes if k == 6 and i in (0, 3) else cells).append(q)
caps = [(12+i, 12+(i+1)%6, 18) for i in range(6)]
rim = set().union(*map(set, holes))
off = sorted(set(range(19)) - rim)

def walks(flips):
    tri = []
    for j, (a,b,c,d) in enumerate(cells):
        tri.extend(((a,b,d),(b,c,d)) if j in flips else ((a,b,c),(a,c,d)))
    return tri + caps

def incidence(tri):
    arcs = Counter((a,b) for f in [outer,*holes,*tri] for a,b in zip(f,f[1:]+f[:1]))
    assert all(a != b and n == 1 and arcs[b,a] == 1 for (a,b),n in arcs.items())
    assert 19 - len(arcs)//2 + len(tri)+3 == 2
    return [sorted(b for a,b in arcs if a == v) for v in range(19)]

# Check the rim test directly on the guarded x--t--y path with poles a,b.
# If a triangle is rainbow, its missing color satisfies its guard and corners.
def fills(w):
    a,x,b,y = range(4)
    for t in range(4):
        c = [*w,t]
        fs = [(a,x,4),(a,4,y),(b,y,4),(b,4,x)]
        if any(len({c[i] for i in f}) != 3 for f in fs):
            continue
        N = [set() for _ in range(9)]
        for g,f in enumerate(fs,5):
            c.append(next(iter(set(range(4)) - {c[i] for i in f})))
            for u,v in combinations((*f,g),2):
                N[u].add(v)
                N[v].add(u)
        assert all(len({c[u] for u in ns}) >= min(3,len(ns)) for ns in N)
        return True
    return False

def rimtest(w):
    return all(w[i] != w[(i+1)%4] for i in range(4)) and (w[0]==w[2] or w[1]==w[3])

accepted = Counter()
for w in product(range(4),repeat=4):
    assert fills(w) == rimtest(w)
    if fills(w):
        accepted["A" if len(set(w))==2 else "B" if w[0]==w[2] else "C"] += 1
print("ordered holes",holes,"flip-bit cells",cells,"local support",dict(accepted),flush=True)

def analyze(tri, control=False):
    N = incidence(tri)
    stars = {v: [j for j,f in enumerate(tri) if v in f] for v in off}
    X = lambda v,c: 1+4*v+c
    R = [77+j for j in range(len(tri))]
    D = {v: 77+len(R)+i for i,v in enumerate(off)}
    top = max(D.values())
    clauses = []
    def neq(u,v,gate=()):
        for c in range(4):
            clauses.append([*gate,-X(u,c),-X(v,c)])
    for v in range(19):
        xs = [X(v,c) for c in range(4)]
        clauses.append(xs)
        clauses.extend([-a,-b] for a,b in combinations(xs,2))
    eq = []
    for q in holes:
        for i in range(4):
            neq(q[i],q[(i+1)%4])
        pair = []
        for u,v in ((q[0],q[2]),(q[1],q[3])):
            top += 1
            pair.append(top)
            for c in range(4):
                clauses.extend(([-top,-X(u,c),X(v,c)],[top,-X(u,c),-X(v,c)]))
        eq.append(pair)
        clauses.append(pair)
    for j,f in enumerate(tri):
        for u,v in combinations(f,2):
            neq(u,v,[-R[j]])
    for v in off:
        for small in combinations(range(4),min(3,len(N[v]))-1):
            clauses.append([-D[v]] + [X(u,c) for u in N[v] for c in range(4) if c not in small])

    m = len(tri)
    H = {v: m+i+1 for i,v in enumerate(off)}
    with Minisat22(bootstrap_with=clauses) as color, Minisat22() as design:
        for v in off:
            inc = [j+1 for j in stars[v]]
            for g in inc:
                design.add_clause([-H[v],-g])
            design.add_clause([H[v],*inc])
        flags = R + list(D.values())
        color.set_phases(flags)
        def word():
            pos = {p for p in color.get_model() if p>0}
            return tuple(next(c for c in range(4) if X(v,c) in pos) for v in range(19))
        def profile(w):
            assert all(rimtest([w[v] for v in q]) for q in holes)
            bad = [j for j,f in enumerate(tri) if len({w[v] for v in f}) != 3]
            deficit = [v for v in off if len({w[u] for u in N[v]}) < min(3,len(N[v]))]
            return bad,deficit
        if control:
            def typ(k,ab):
                a,b = ab
                return {"A":[a,b],"B":[a,-b],"C":[-a,b]}[k]
            for label,req in [("unguarded",list(D.values())),("all guarded",R),
                              ("one map for every mask",flags)]:
                support = [a+b for a,b in product("ABC",repeat=2)
                           if color.solve(assumptions=req+typ(a,eq[0])+typ(b,eq[1]))]
                print("unflipped",label,support,flush=True)
        if color.solve(assumptions=flags):
            w = word()
            assert profile(w) == ([],[])
            return [("".join(map(str,w)),[],[])],None

        cert = []
        while design.solve():
            pos = {p for p in design.get_model() if p>0}
            chosen = {j for j in range(m) if j+1 in pos}
            req = [R[j] for j in sorted(chosen)] + [D[v] for v in off if chosen.isdisjoint(stars[v])]
            if not color.solve(assumptions=req):
                return cert,sorted(chosen)
            w = word()
            # Improve the cover, without requiring properness in the actual decision.
            bad,deficit = profile(w)
            keep = set(flags)-{R[j] for j in bad}-{D[v] for v in deficit}
            assert set(req) <= keep
            for f in list(D.values())+R:
                if f not in keep and color.solve(assumptions=sorted(keep|{f})):
                    w = word()
                    bad,deficit = profile(w)
                    keep = set(flags)-{R[j] for j in bad}-{D[v] for v in deficit}
            assert chosen.isdisjoint(bad) and all(not chosen.isdisjoint(stars[v]) for v in deficit)
            cert.append(("".join(map(str,w)),bad,deficit))
            # The next design must select a nonrainbow face or leave a deficit unguarded.
            design.add_clause([j+1 for j in bad]+[H[v] for v in deficit])
        return cert,None

start = monotonic()
tot = Counter()
hard = (0,None)
print("control bounded triangles",walks(()),flush=True)
for k in range(len(cells)+1):
    hist = Counter()
    for flips in combinations(range(len(cells)),k):
        tri = walks(flips)
        cert,candidate = analyze(tri,control=(k==0))
        if candidate is not None:
            print("CANDIDATE flip bits",flips,"guard face indices",candidate,
                  "triangles",tri,"holes",holes,"outer",outer,flush=True)
            raise SystemExit
        hist[len(cert)] += 1
        if len(cert)>hard[0]:
            hard = (len(cert),(flips,cert))
        if monotonic()-start > 235:
            print("PARTIAL completed ranks",dict(tot),"current rank",k,dict(hist),
                  "last flips",flips,"largest cover",hard,flush=True)
            raise SystemExit
    tot.update(hist)
    print("flip size",k,"cover-size histogram",dict(sorted(hist.items())),flush=True)
print("ALL cell flip sets",sum(tot.values()),"guarded designs",sum(tot.values())*2**26,
      "cover sizes",dict(sorted(tot.items())),"largest cover example",hard,flush=True)
```
