```python
from itertools import combinations, product
from collections import Counter
from time import monotonic
from pysat.solvers import Minisat22

# Compute inclusion-minimal *joint supports* over all guard masks. A support
# contains exact pairs in {A,B,C}^2, not just the two marginal supports.
outer = (5,4,3,2,1,0)
holes, cells = [], []
for s in (0,6):
    for i in range(6):
        j = (i+1)%6
        q = (s+i,s+j,s+6+j,s+6+i)
        (holes if s==6 and i in (0,3) else cells).append(q)
caps = [(12+i,12+(i+1)%6,18) for i in range(6)]
off = sorted(set(range(19)).difference(*holes))
names = [''.join(p) for p in product("ABC",repeat=2)]
def cellfaces(flips):
    tri = []
    for i,(a,b,c,d) in enumerate(cells):
        tri.extend(((a,b,d),(b,c,d)) if i in flips else ((a,b,c),(a,c,d)))
    return tri+caps

def arcs(f):
    return zip(f,f[1:]+f[:1])
def flip(tri,u,v):
    f, = [f for f in tri if (u,v) in arcs(f)]
    g, = [g for g in tri if (v,u) in arcs(g)]
    c, = set(f)-{u,v}
    d, = set(g)-{u,v}
    assert not any(c in h and d in h for h in [outer,*holes,*tri])
    return [h for h in tri if h not in (f,g)]+[(c,u,d),(d,v,c)]

def X(v,c): return 1+4*v+c
fixed = []
pals = range(4)
for v in range(19):
    xs = [X(v,c) for c in pals]
    fixed += [xs]+[[-a,-b] for a,b in combinations(xs,2)]
def neq(u,v):
    return [[-X(u,c),-X(v,c)] for c in pals]
for i,q in enumerate(holes):
    for u,v in arcs(q):
        fixed += neq(u,v)
    for j,(u,v) in enumerate(((q[0],q[2]),(q[1],q[3]))):
        e = 77+2*i+j
        for c in pals:
            fixed += [[-e,-X(u,c),X(v,c)],[e,-X(u,c),-X(v,c)]]
fixed += [[X(6,0)],[X(7,1)]]  # Global color renaming on a mandatory dichromatic rim edge.
br = []
for name in names:
    br.append([sign*(77+2*i+j) for i,t in enumerate(name)
               for j,sign in enumerate({'A':(1,1),'B':(1,-1),'C':(-1,1)}[t])])

def indices(n):
    while n:
        b = n & -n
        yield b.bit_length()-1
        n ^= b

def supports(tri):
    A = Counter(pair for f in [outer,*holes,*tri] for pair in arcs(f))
    assert len(tri)==26 and len(A)==92 and all(u!=v and n==A[v,u]==1 for (u,v),n in A.items())
    N = {v:tuple(u for a,u in A if a==v) for v in off}
    m = len(tri)
    inc = [sum(1<<j for j,f in enumerate(tri) if v in f) for v in off]
    R = list(range(81,81+m))
    D = list(range(81+m,81+m+len(off)))
    flags = R+D
    cs = list(fixed)
    for r,f in zip(R,tri):
        for u,v in combinations(f,2):
            cs.extend([-r,*p] for p in neq(u,v))
    for d,v in zip(D,off):
        cs.extend([-d]+[X(u,c) for u in N[v] for c in S]
                  for S in combinations(pals,5-min(3,len(N[v]))))
    # In the mask solver, bits 0..25 select guards, and the next bits select
    # precisely the off-rim vertices *not* incident with a selected guard.
    alive = [1+len(flags)+k for k in range(9)]
    cert = [[] for _ in names]
    mins = {}
    queries = proposals = 0
    with Minisat22(bootstrap_with=cs) as sat, Minisat22() as mask:
        for i,z in enumerate(inc):
            h = m+i+1
            for j in indices(z):
                mask.add_clause([-h,-j-1])
            mask.add_clause([h,*[j+1 for j in indices(z)]])
        sat.set_phases(flags)
        def signature(k):
            pos = set(sat.get_model())
            w = tuple(next(c for c in pals if X(v,c) in pos) for v in range(19))
            typ = ''
            for q in holes:
                a,x,b,y = (w[v] for v in q)
                assert a!=x and x!=b and b!=y and y!=a and (a==b or x==y)
                typ += 'A' if a==b and x==y else 'B' if a==b else 'C'
            assert typ==names[k]
            return (sum(1<<j for j,f in enumerate(tri) if len({w[v] for v in f})<3)
                    | sum(1<<(m+i) for i,v in enumerate(off)
                          if len({w[u] for u in N[v]})<min(3,len(N[v]))))
        def record(k,bad):
            cert[k].append(bad)
            # If none of this word's blockers is selected, this exact type lives.
            mask.add_clause([alive[k],*[j+1 for j in indices(bad)]])
        for k in range(9):
            queries += 1
            if sat.solve(assumptions=br[k]+flags):
                assert signature(k)==0
                record(k,0)
        universals = sum((bool(c)<<k) for k,c in enumerate(cert))
        def check(g):
            nonlocal proposals,queries
            proposals += 1
            design = g | sum(1<<(m+i) for i,z in enumerate(inc) if not g&z)
            S = 0
            for k in range(9):
                if any(not (design & bad) for bad in cert[k]):
                    S |= 1<<k
                    continue
                queries += 1
                if not sat.solve(assumptions=br[k]+[flags[j] for j in indices(design)]):
                    continue
                bad = signature(k)
                assert not bad & design
                for j in list(range(m,len(flags)))+list(range(m)):
                    if bad>>j & 1:
                        queries += 1
                        if sat.solve(assumptions=br[k]+[v for i,v in enumerate(flags)
                                                         if i==j or not (bad>>i & 1)]):
                            improved = signature(k)
                            assert improved & ~bad == 0 and not improved>>j & 1
                            bad = improved
                record(k,bad)
                S |= 1<<k
            # This exact support occurs at g. Ignore every mask whose *known*
            # witnesses already contain S: its real support cannot be smaller.
            mask.add_clause([-alive[k] for k in indices(S)])
            if not any(T&S==T for T in mins):
                for T in list(mins):
                    if T&S==S:
                        del mins[T]
                mins[S] = g
            return S
        bare = check(0)
        full = check((1<<m)-1)
        while mask.solve():
            pos = set(mask.get_model())
            g = sum(1<<j for j in range(m) if j+1 in pos)
            check(g)
    return mins,universals,bare,full,proposals,queries

def labels(S):
    return [names[k] for k in indices(S)]
def branches(S):
    return sorted({a+b for k in indices(S)
                   for a in {'A':'PT','B':'P','C':'T'}[names[k][0]]
                   for b in {'A':'PT','B':'P','C':'T'}[names[k][1]]})
def detail(tri,out):
    mins,U,bare,full,p,q = out
    return {'universal':labels(U),'bare':labels(bare),'full':labels(full),
            'minimal':[(labels(S),list(indices(g))) for S,g in sorted(mins.items())],
            'proposals':p}
start = monotonic()
# First classify the previously found distance-four nonuniversal exterior.
hard = cellfaces(())
for e in [(1,7),(2,9),(11,12),(11,17)]:
    hard = flip(hard,*e)
out = supports(hard)
print("interacting control",detail(hard,out),"facial walks",hard,flush=True)

total = Counter()
corehist = Counter()
nh = Counter()
pcount = qcount = num = 0
best = (5,10)
for k in range(11):
    rank = Counter()
    for flips in combinations(range(10),k):
        tri = cellfaces(flips)
        mins,U,bare,full,p,q = out = supports(tri)
        if not flips:
            print("unflipped",detail(tri,out),flush=True)
        core = 511
        for S in mins:
            core &= S
        score = min((len(branches(S)),S.bit_count()) for S in mins)
        if score < best:
            best = score
            S,g = next((S,g) for S,g in mins.items() if (len(branches(S)),S.bit_count())==score)
            print("new minimum",score,"cell flips",flips,"selected guard triangles",
                  [tri[j] for j in indices(g)],"exact support",labels(S),
                  "surviving branches",branches(S),flush=True)
            if S==0:
                print("CANDIDATE facial walks",tri,"outer",outer,"holes",holes,flush=True)
                raise SystemExit
        total[score] += 1
        rank[score] += 1
        corehist[core.bit_count()] += 1
        nh[len(mins)] += 1
        num += 1
        pcount += p
        qcount += q
        if monotonic()-start>235:
            print("PARTIAL completed",num,"last flips",flips,"hist",dict(sorted(total.items())),
                  "unavoidable type count",dict(sorted(corehist.items())),
                  "number of minimal supports",dict(sorted(nh.items())),flush=True)
            raise SystemExit
    print("rank",k,"worst (branches,types) per layout",dict(sorted(rank.items())),flush=True)
print("COMPLETE",num,"layouts",num*2**26,"designs","worst-support histogram",
      dict(sorted(total.items())),"unavoidable type count",dict(sorted(corehist.items())),
      "number of minimal supports",dict(sorted(nh.items())),
      "masks explicitly queried",pcount,"color SAT queries",qcount,
      "elapsed",round(monotonic()-start,2),flush=True)
```
